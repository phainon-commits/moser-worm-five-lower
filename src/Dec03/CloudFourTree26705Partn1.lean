import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree26705
def cn1 : Cut := ⟨26705,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,6458161865649291)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨12510776951500288,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨15317673701762304,[0, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨44229143384665344,[0, 10, 1, 11, 5]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
end FifthStrict.CloudFourTree26705
