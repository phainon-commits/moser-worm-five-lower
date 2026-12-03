import Dec03.CloudFourTree21453Partn0
import Dec03.CloudFourTree21453Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21453
def cn : Cut := ⟨21453,[(14148475504056880,16506554754733027),(113187804032455044,141484755040568805),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,14796077216599082),(0,2719696793371278),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (5439393586742556) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (5439393586742556) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree21453
