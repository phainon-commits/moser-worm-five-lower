import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22788
def cn : Cut := ⟨22788,[(61899580330248853,62489100142917890),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-6727251943384680,-6458161865649292),(7819128280942424,8159090380113834),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨7458361630606753,[7, 1, 3, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19611641930345114,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨17985441318612155,[0, 9, 2, 10, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21332372233659981,[7, 10, 1, 3, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5669776924703931,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22788
