import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree36476
def cn10 : Cut := ⟨36476,[(61310060517579817,62489100142917890),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,8499052479285243),(-11301783264886261,-10763603109415486),(2549715743785573,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨2334041883493888,[1, 4, 12, 0, 9, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8359480021644032,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21049941269495040,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1483093135356160,[7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16199117192595456,[12, 0, 9, 6, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5445698277369856,[1, 4, 12, 0, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨17186222257973504,[5, 12, 0, 9, 2, 7, 10, 3]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)) .done))) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
end FifthStrict.CloudFourTree36476
