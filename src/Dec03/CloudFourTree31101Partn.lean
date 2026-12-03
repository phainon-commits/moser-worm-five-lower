import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree31101
def cn : Cut := ⟨31101,[(0,4716158501352293),(311266461089251372,314803579965265592),(0,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]⟩
def fn : AnnotatedLeaf := [⟨⟨21032614150400440,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39178793366492923,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11846186521034572,[9, 7, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree31101
