import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22778
def cn : Cut := ⟨22778,[(61899580330248853,62489100142917890),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11301783264886261,-11032693187150874),(2379734694199868,2549715743785573),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨16595438278016879,[7, 1, 11, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨27609153152222825,[7, 1, 11, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨5426527703327084,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨22426474904361146,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22778
