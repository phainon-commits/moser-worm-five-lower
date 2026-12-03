import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22784
def cn : Cut := ⟨22784,[(61899580330248853,62489100142917890),(312150740808254927,312592880667756704),(5305678314021330,5747818173523107),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(7989109330528129,8159090380113834),(-11032693187150874,-10763603109415486),(2379734694199868,2549715743785573),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨15712275345157585,[0, 9, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2329441657417774,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24252222328046351,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23714233052604194,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨6049421654702030,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22784
