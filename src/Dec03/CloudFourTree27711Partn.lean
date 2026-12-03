import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree27711
def cn : Cut := ⟨27711,[(0,1179039625338073),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12614210018503584),(-4079545190056918,0),(2152720621883097,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨1163965319662158,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20648270577052642,[4, 7, 0, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20388114256309918,[0, 9, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29857243884903216,[4, 12, 0, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree27711
