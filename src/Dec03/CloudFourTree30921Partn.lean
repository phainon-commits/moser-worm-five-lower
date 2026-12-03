import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree30921
def cn : Cut := ⟨30921,[(66026219018932111,70742377520284405),(205152894808824767,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,2152720621883097)]⟩
def fn : AnnotatedLeaf := [⟨⟨38202640321826994,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2892646709980456,[0, 2, 1, 3, 5, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27797079593165997,[0, 7, 8, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3165227412954487,[0, 7, 8, 1, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree30921
