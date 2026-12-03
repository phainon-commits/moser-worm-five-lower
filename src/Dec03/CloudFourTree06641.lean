import Dec03.CloudFourTree06641Partn0
import Dec03.CloudFourTree06641Partn1
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree06641
def cn : Cut := ⟨6641,[(0,4716158501352293),(314803579965265592,316572139403272702),(0,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,6458161865649291)]⟩
theorem splitn : WormCoverage.split cn.box 8 (3229080932824645) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (3229080932824645) splitn arean0 arean1
def cuts : List Cut := [cn]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  have hc : c = cn := List.mem_singleton.mp h
  subst c
  exact arean
#print axioms covers
end FifthStrict.CloudFourTree06641
