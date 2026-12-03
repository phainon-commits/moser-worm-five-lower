import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree34932
def cn0 : Cut := ⟨34932,[(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(14148475504056880,15917034942063990),(-27196967933712784,-21757574346970227),(-13203385333275000,-8610882487532389),(-21757574346970227,-16442649805577055),(-19372078873307007,-17221764975064777),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨19456198499927649,[4, 5, 6, 7, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨51000396128391524,[4, 6, 7, 10, 1, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1600999409608761,[4, 5, 6, 7, 10, 1, 8, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨34932,[(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(14148475504056880,15917034942063990),(-27196967933712784,-21757574346970227),(-13203385333275000,-8610882487532389),(-16442649805577055,-11127725264183883),(-19372078873307007,-17221764975064777),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨19456198499927649,[4, 5, 6, 7, 1, 11]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨51000396128391524,[4, 6, 7, 10, 1, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1600999409608761,[4, 5, 6, 7, 10, 1, 8, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨34932,[(70742377520284405,75458536021636699),(367860363105478894,382008838609535774),(14148475504056880,15917034942063990),(-27196967933712784,-21757574346970227),(-13203385333275000,-8610882487532389),(-21757574346970227,-11127725264183883),(-19372078873307007,-17221764975064777),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-16442649805577055) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-16442649805577055) splitn arean0 arean1
end FifthStrict.CloudFourTree34932
