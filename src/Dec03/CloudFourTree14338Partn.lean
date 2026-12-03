import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14338
def cn : Cut := ⟨14338,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,4863538454519552),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(7819128280942424,8159090380113834),(-9418152720738551,-9149062643003164),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨17406834529057653,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨15804268305392177,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨16639160015832927,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22207331187645178,[0, 7, 8, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14338
