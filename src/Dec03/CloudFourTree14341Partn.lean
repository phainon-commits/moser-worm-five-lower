import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14341
def cn : Cut := ⟨14341,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(7819128280942424,8159090380113834),(-9687242798473938,-9149062643003164),(3059658892542687,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨443161047918368,[0, 2, 10, 3, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18172521729551363,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨4162817207215724,[8, 10, 3, 6, 12, 0, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨29605458944035220,[0, 9, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6206942491166989,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13466692618040269,[2, 10, 3, 6, 12, 0]⟩,(.rotate 3 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14341
