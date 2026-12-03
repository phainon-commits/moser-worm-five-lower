import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree19355
def cn11 : Cut := ⟨19355,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(5305678314021330,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(439979345739945,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨23532136931515059,[0, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨48525457106412876,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
end FifthStrict.CloudFourTree19355
