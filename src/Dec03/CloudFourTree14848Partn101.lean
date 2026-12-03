import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14848
def cn101 : Cut := ⟨14848,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(8839014578456653,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨10129785521064187,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨27949672337660941,[0, 2, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨13959132369131408,[2, 10, 3, 4, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨13945230946032017,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6073772864039379,[0, 9, 6, 7, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def tn101 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done))
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
end FifthStrict.CloudFourTree14848
