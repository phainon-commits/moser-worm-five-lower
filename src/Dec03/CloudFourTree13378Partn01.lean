import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree13378
def cn01 : Cut := ⟨13378,[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8994405428919557,15377641808288212),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨5351571952856951,[2, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨15274842066733100,[2, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12631955137784145,[2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9641504096543174,[2, 10, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21012649280874402,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8145071503136162,[4, 9, 7, 1, 11, 8]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
end FifthStrict.CloudFourTree13378
