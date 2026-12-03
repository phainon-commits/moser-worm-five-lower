import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21388
def cn100 : Cut := ⟨21388,[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(17678029156913308,19717801751941767),(-12916323731298583,-9687242798473938),(16318180760227669,19037877553598947),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨14110256181144026,[0, 9, 2, 8, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨956880606417824,[0, 9, 7, 8, 3, 6, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21984019969904453,[0, 9, 7, 8, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3920756089365542,[0, 2, 8, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨31085681191096089,[0, 9, 8, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := (.branch (0,3) .done .done)
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
end FifthStrict.CloudFourTree21388
