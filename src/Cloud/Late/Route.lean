import Cloud.Late.Group00
import Cloud.Late.Group01
import Cloud.Late.Group02
import Cloud.Late.Group03
import Cloud.Late.Group04
import Cloud.Late.Group05
import Cloud.Late.Group06
import Cloud.Late.Group07
import Cloud.Late.Group08
import Cloud.Late.Group09
import Cloud.Late.Group10
import Cloud.Late.Group11
import Cloud.Late.Group12
import Cloud.Late.Group13
import Cloud.Late.Group14
import Cloud.Late.Group15
import Cloud.Late.Group16
import Cloud.Late.Group17
import Cloud.Late.Group18
import Cloud.Late.Group19
import Cloud.Late.Group20
import Cloud.Late.Group21
import Cloud.Late.Group22
import Cloud.Late.Group23
import Cloud.Late.Group24
import Cloud.Late.Group25
import Cloud.Late.Group26
import Cloud.Late.Group27
import Cloud.Late.Group28
import Cloud.Late.Group29
import Cloud.Late.Group30
import Cloud.Late.Group31
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def Obligations : Prop := Gaps03 ∧ Gaps04 ∧ Gaps07 ∧ Gaps08 ∧ Gaps10 ∧ Gaps14 ∧ Gaps15 ∧ Gaps18 ∧ Gaps19 ∧ Gaps23 ∧ Gaps24 ∧ Gaps28 ∧ Gaps31 ∧ True
theorem carries (stop : Obligations) :
    SemanticRoute.Carries stationaryView.lookup frozen := by
  intro p w hit
  obtain ⟨k,b,h,hp⟩ := hit
  have bound := part_bound h
  have decodeMem := decoded h
  have kg : k.1 / 32 < 32 := by omega
  have jm : k.1 % 32 < 32 := Nat.mod_lt _ (by decide)
  have combine : 32*(k.1/32)+(k.1%32) = k.1 := by omega
  have all : Good (decode (32*(k.1/32)+(k.1%32))) := by
    generalize e : k.1 / 32 = grp at kg ⊢
    interval_cases grp
    · exact group00 (trivial) _ jm
    · exact group01 (trivial) _ jm
    · exact group02 (trivial) _ jm
    · exact group03 (stop.1) _ jm
    · exact group04 (stop.2.1) _ jm
    · exact group05 (trivial) _ jm
    · exact group06 (trivial) _ jm
    · exact group07 (stop.2.2.1) _ jm
    · exact group08 (stop.2.2.2.1) _ jm
    · exact group09 (trivial) _ jm
    · exact group10 (stop.2.2.2.2.1) _ jm
    · exact group11 (trivial) _ jm
    · exact group12 (trivial) _ jm
    · exact group13 (trivial) _ jm
    · exact group14 (stop.2.2.2.2.2.1) _ jm
    · exact group15 (stop.2.2.2.2.2.2.1) _ jm
    · exact group16 (trivial) _ jm
    · exact group17 (trivial) _ jm
    · exact group18 (stop.2.2.2.2.2.2.2.1) _ jm
    · exact group19 (stop.2.2.2.2.2.2.2.2.1) _ jm
    · exact group20 (trivial) _ jm
    · exact group21 (trivial) _ jm
    · exact group22 (trivial) _ jm
    · exact group23 (stop.2.2.2.2.2.2.2.2.2.1) _ jm
    · exact group24 (stop.2.2.2.2.2.2.2.2.2.2.1) _ jm
    · exact group25 (trivial) _ jm
    · exact group26 (trivial) _ jm
    · exact group27 (trivial) _ jm
    · exact group28 (stop.2.2.2.2.2.2.2.2.2.2.2.1) _ jm
    · exact group29 (trivial) _ jm
    · exact group30 (trivial) _ jm
    · exact group31 (stop.2.2.2.2.2.2.2.2.2.2.2.2.1) _ jm
  rw [combine] at all
  exact all (k,b) decodeMem p w hp
#print axioms carries
end FifthStrict.CloudLate
