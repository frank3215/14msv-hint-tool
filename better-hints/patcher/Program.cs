using Mono.Cecil;
using Mono.Cecil.Cil;

using var game = ModuleDefinition.ReadModule(args[0]);
using var mod = ModuleDefinition.ReadModule(args[1]);
var player = game.GetType("Player") ?? throw new InvalidOperationException("找不到 Player，游戏版本不兼容。");
var bridge = mod.GetType("BetterHints.Bridge");

Hook("ShowHints", "OnHint", "System.String[]");
Hook("_Process", "OnFrame", "System.Single");
PreservePerfectOnHint();
game.Write(args[2]);

void PreservePerfectOnHint()
{
    var method = player.Methods.Single(m => m.Name == "GetHints" && m.HasBody && m.Parameters.Count == 0);
    var penalties = method.Body.Instructions.Where(i => i.OpCode.Code is Code.Call or Code.Callvirt &&
        i.Operand is MethodReference callee &&
        callee.DeclaringType.FullName == player.FullName && callee.Name == "SetImperfect" &&
        callee.ReturnType.FullName == "System.Void" && callee.Parameters.Count == 1 &&
        callee.Parameters[0].ParameterType.FullName == "System.Boolean").ToArray();
    // Both the normal and the no-guess mode call this when a hint is not free.
    if (penalties.Length != 2 || penalties.Any(i => i.Previous?.OpCode != OpCodes.Ldc_I4_1))
        throw new InvalidOperationException("找不到兼容的提示扣星逻辑，游戏版本不兼容。");
    var il = method.Body.GetILProcessor();
    foreach (var penalty in penalties)
    {
        // Discard the bool and receiver; do not restore a star lost for another reason.
        penalty.OpCode = OpCodes.Pop;
        penalty.Operand = null;
        il.InsertAfter(penalty, il.Create(OpCodes.Pop));
    }
}

void Hook(string name, string callback, string parameter)
{
    var method = player.Methods.SingleOrDefault(m => m.Name == name && m.HasBody &&
        m.ReturnType.FullName == "System.Void" && m.Parameters.Count == 1 &&
        m.Parameters[0].ParameterType.FullName == parameter)
        ?? throw new InvalidOperationException($"找不到兼容的 Player.{name}。");
    var target = bridge.Methods.Single(m => m.Name == callback);
    // The mod was compiled against this very assembly. Keep Player local in
    // the method reference instead of importing a self assembly reference.
    var imported = new MethodReference(target.Name, game.TypeSystem.Void, game.ImportReference(bridge));
    imported.Parameters.Add(new ParameterDefinition(player));
    if (target.Parameters.Count == 2)
        imported.Parameters.Add(new ParameterDefinition(method.Parameters[0].ParameterType));
    var il = method.Body.GetILProcessor();
    foreach (var ret in method.Body.Instructions.Where(i => i.OpCode == OpCodes.Ret).ToArray())
    {
        // Reuse the original instruction so existing branches to ret still run the hook.
        ret.OpCode = OpCodes.Ldarg_0;
        var cursor = ret;
        if (target.Parameters.Count == 2)
        {
            cursor = il.Create(OpCodes.Ldarg_1);
            il.InsertAfter(ret, cursor);
        }
        var call = il.Create(OpCodes.Call, imported);
        il.InsertAfter(cursor, call);
        il.InsertAfter(call, il.Create(OpCodes.Ret));
    }
}
