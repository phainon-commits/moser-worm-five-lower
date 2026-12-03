import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14614
def cn : Cut := ⟨14614,[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-11301783264886261,-10763603109415486),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨7602056643393412,[7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21023224237202627,[2, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2982929525460104,[2, 1, 3, 5, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨7336004802053041,[7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33113378829818750,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14614
