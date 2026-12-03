import Cloud.Late.Archive113
import Cloud.LateCap.B8b93a38f4f3a573603
import Cloud.LateCap.Be445e4105fadc2c121
import Cloud.LateTail.Partial10P0768Hole0047
namespace FifthStrict.CloudLateUnion.Small0768H0047
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def Remaining : Prop := CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0000 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0001 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0002 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0003 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0004 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0006 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0007 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0008 ∧ CloudLate.Reaches FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0009 ∧ True
theorem reaches (h : Remaining) : CloudLate.Reaches CloudLate.Part0768.hole47 :=
  FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.reaches ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0005 FifthStrict.CloudLateCap.Be445e4105fadc2c121.b (by decide +kernel) FifthStrict.CloudLateCap.Be445e4105fadc2c121.reaches),h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,(CloudLate.reachSubbox FifthStrict.CloudLate.LateTail.Partial10P0768Hole0047.open0010 FifthStrict.CloudLateCap.B8b93a38f4f3a573603.b (by decide +kernel) FifthStrict.CloudLateCap.B8b93a38f4f3a573603.reaches),True.intro⟩
end FifthStrict.CloudLateUnion.Small0768H0047
