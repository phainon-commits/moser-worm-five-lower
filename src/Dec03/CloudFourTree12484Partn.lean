import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree12484
def cn : Cut := ⟨12484,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(13950828668167260,16318180760227669),(-14385585279491337,-12916323731298583),(10878787173485113,13086454593125892),(-17221764975064777,-15069044353181680),(5439393586742556,9488817801771695),(-4305441243766195,0)]⟩
def fn : AnnotatedLeaf := [⟨⟨23816658700742252,[0, 2, 5, 11, 12]⟩,.terminal⟩,⟨⟨34548800000812193,[0, 9, 2, 5, 11, 1, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13692135336373490,[5, 10, 1, 0, 8]⟩,.terminal⟩]
def tn : CornerProof.Search := (.branch (0,3) .done .done)
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree12484
