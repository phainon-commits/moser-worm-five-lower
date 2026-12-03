import Cloud.Late.Core
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072

/-- A certified contraction preserves every pose at or below the area limit. -/
def Preserves (source tight : Box) : Prop :=
  ∀ p w, Endpoint.NativeInside p source → ¬ U4 < normArea5 p w →
    Endpoint.NativeInside p tight

theorem underContraction {source tight : Box} (h : Preserves source tight)
    (after : Reaches tight) : Reaches source := by
  intro p w hit
  by_cases already : U4 < normArea5 p w
  · exact .inl already
  · exact after p w (h p w hit already)

end FifthStrict.CloudLate
