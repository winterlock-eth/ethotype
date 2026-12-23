import Single.Check
import Factory.Check
import Blanc.Lift.WalkKitSupport
open Jaune Blanc Blanc.Lift

namespace Blanc.Lift.PccSingle
theorem lifted {s : Sevm} {pre post : Devm} (image : s.code = code)
    (fork : CoveredFork s.benvStat.fork)
    (run : Exec 0 s pre (.ok post)) : SProg.Run cert.prog s pre post :=
  lift_sound cert_check image fork run
#print axioms lifted
#eval IO.FS.writeBinFile "Single/verified.bin" code
end Blanc.Lift.PccSingle

#eval IO.FS.writeBinFile "Factory/verified.bin" PccFactory.code
