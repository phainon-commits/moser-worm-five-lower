import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree11174
def cn : Cut := ⟨11174,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨20596700435853581,[2, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16430188702207690,[2, 10, 1, 4, 7, 0, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35030704899866664,[4, 7, 0, 9, 2, 5, 1, 11]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree11174
