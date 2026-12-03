import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22415
def cn : Cut := ⟨22415,[(61310060517579817,62489100142917890),(311266461089251372,312150740808254927),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8159090380113834,8499052479285243),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨33308330395566318,[0, 9, 7, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨8136122030150367,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨1253453450815850,[0, 7, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨912620886560430,[0, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨1203715840596620,[0, 6, 7, 3, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12200375630039170,[0, 6, 7, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15042975804199178,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22415
