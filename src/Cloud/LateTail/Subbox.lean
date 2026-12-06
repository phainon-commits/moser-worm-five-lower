import Cloud.Late.Core
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate.LateTail
 theorem reachSubbox (small large : Box) (ok : contained small large = true)
    (proof : Reaches large) : Reaches small := by
  intro p w hp
  exact proof p w (DirectRoute.widen ok hp)
end FifthStrict.CloudLate.LateTail
