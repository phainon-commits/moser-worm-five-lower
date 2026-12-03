import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22455
def cn : Cut := ⟨22455,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨678740165971986,[0, 2, 3, 5, 12]⟩,.terminal⟩,⟨⟨16556810723868938,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8602732413358728,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨46219310734728282,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree22455
