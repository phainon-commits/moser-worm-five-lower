import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35518
def cn0000 : Cut := ⟨35518,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0000 : AnnotatedLeaf := [⟨⟨42453841400962457,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23260919520691810,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6342833116273668,[0, 9, 5, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩]
def tn0000 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
theorem checkn0000 : CornerKernel.rawCheck fn0000 tn0000 cn0000.box = true := by decide +kernel
theorem arean0000 : StrictCut cn0000 := physical cn0000 fn0000 tn0000 checkn0000
def cn0001 : Cut := ⟨35518,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0001 : AnnotatedLeaf := [⟨⟨4378054690084530,[0, 5, 11, 4, 12]⟩,.terminal⟩,⟨⟨3047034987535194,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20180405182611388,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨6618239972532369,[0, 2, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37833859205164453,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn0001 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,0) (.branch (2,1) .done .done) (.branch (2,1) .done .done))) .done))
theorem checkn0001 : CornerKernel.rawCheck fn0001 tn0001 cn0001.box = true := by decide +kernel
theorem arean0001 : StrictCut cn0001 := physical cn0001 fn0001 tn0001 checkn0001
def cn000 : Cut := ⟨35518,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn000 : WormCoverage.split cn000.box 5 (8159090380113834) = some (cn0000.box,cn0001.box) := by decide +kernel
theorem arean000 : StrictCut cn000 :=
  CloudFourSplit.join cn000 cn0000 cn0001 5 (8159090380113834) splitn000 arean0000 arean0001
def cn001 : Cut := ⟨35518,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨4378054690084530,[0, 5, 11, 4, 12]⟩,.terminal⟩,⟨⟨3047034987535194,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20180405182611388,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨6618239972532369,[0, 2, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37833859205164453,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨35518,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 3 (19037877553598947) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 3 (19037877553598947) splitn00 arean000 arean001
def cn01 : Cut := ⟨35518,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨819414748047719,[0, 5, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5579318049264354,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13715593914241871,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29968615730369616,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21974651596004374,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,1) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) (.branch (2,1) (.branch (0,0) .done .done) .done))))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35518,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 0 (66026219018932111) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 0 (66026219018932111) splitn0 arean00 arean01
end FifthStrict.CloudFourTree35518
