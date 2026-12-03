import Cloud.Late.Archive113
import Cloud.LateCap.Be525e350aa65d5e217
import Cloud.LateTail.Partial10P0768Hole0011
namespace FifthStrict.CloudLateUnion.Small0768H0011
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def Remaining : Prop := CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0011.open0000 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0011.open0001 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0011.open0002 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0011.open0004 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0011.open0005 ∧ True
theorem reaches (h : Remaining) : CloudLate.Reaches CloudLate.Part0768.hole11 :=
  FifthStrict.CloudLate.LateTail.Partial10P0768Hole0011.reaches ⟨h.1,h.2.1,h.2.2.1,(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0011.open0003 FifthStrict.CloudLateCap.Be525e350aa65d5e217.b (by decide +kernel) FifthStrict.CloudLateCap.Be525e350aa65d5e217.reaches),h.2.2.2.1,h.2.2.2.2.1,True.intro⟩
end FifthStrict.CloudLateUnion.Small0768H0011
