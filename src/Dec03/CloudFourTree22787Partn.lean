import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22787
def cn : Cut := ⟨22787,[(61899580330248853,62489100142917890),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7819128280942424,7989109330528129),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨2956511845348025,[0, 9, 6, 7, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨7168781038968378,[7, 1, 11, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨23764195626632234,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨26297297985738708,[7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨2059114422580023,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9811693118660565,[2, 10, 1, 11, 4, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22787
