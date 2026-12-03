import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14587
def cn : Cut := ⟨14587,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-11301783264886261,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn : AnnotatedLeaf := [⟨⟨740860225158550,[0, 6, 2, 10, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨11208749633166296,[0, 2, 10, 3, 5, 12]⟩,.terminal⟩,⟨⟨13169376598847294,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨21419592813821343,[7, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨6775159650953576,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨18743855115980873,[0, 9, 6, 7, 10, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree14587
