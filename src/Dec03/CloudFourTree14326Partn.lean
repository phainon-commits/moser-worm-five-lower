import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14326
def cn : Cut := ⟨14326,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6727251943384680,-6458161865649292),(7139204082599604,7479166181771014),(-9149062643003164,-8610882487532389),(2719696793371278,3059658892542687),(-2152720621883098,-1883630544147711)]⟩
def fn : AnnotatedLeaf := [⟨⟨324175658419185,[0, 9, 7, 8, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨13419682775026468,[0, 9, 8, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨12708600350604092,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨26474779848782093,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19130355405096096,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14326
