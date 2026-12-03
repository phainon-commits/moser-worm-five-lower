import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35500
def cn010 : Cut := ⟨35500,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨16381398256571430,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3307668169861508,[0, 9, 5, 1, 7, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8974270447475133,[0, 2, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11135150366903927,[0, 5, 1, 7, 12]⟩,.terminal⟩,⟨⟨7200894002985758,[0, 9, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14475719313627213,[0, 9, 8, 5, 1, 7, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8042801312839635,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2539692167663327,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,3) (.branch (2,0) (.branch (0,1) (.branch (2,1) .done .done) .done) (.branch (2,1) .done .done)) .done) (.branch (2,0) (.branch (0,1) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done) (.branch (0,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done)))))
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn0110 : Cut := ⟨35500,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0110 : AnnotatedLeaf := [⟨⟨11965727544878335,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5110697462108298,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3659969705013578,[0, 9, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2231235222633934,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26978988136334322,[5, 1, 7, 12, 0]⟩,.terminal⟩,⟨⟨14516421247275897,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7594554719683569,[0, 9, 8, 5, 10, 1, 3, 7, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩]
def tn0110 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done .done)) (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done))) (.branch (1,0) (.branch (2,1) .done .done) (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done))))))
theorem checkn0110 : CornerKernel.rawCheck fn0110 tn0110 cn0110.box = true := by decide +kernel
theorem arean0110 : StrictCut cn0110 := physical cn0110 fn0110 tn0110 checkn0110
def cn0111 : Cut := ⟨35500,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0111 : AnnotatedLeaf := [⟨⟨6203531513251901,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11211433634429021,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6009432422150131,[0, 5, 1, 3, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20477897913958329,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21951767040886650,[5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1477732278659883,[0, 9, 5, 10, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4725799234592018,[0, 9, 5, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn0111 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (2,0) (.branch (2,1) (.branch (1,1) (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done) .done) (.branch (2,1) .done .done))))
theorem checkn0111 : CornerKernel.rawCheck fn0111 tn0111 cn0111.box = true := by decide +kernel
theorem arean0111 : StrictCut cn0111 := physical cn0111 fn0111 tn0111 checkn0111
def cn011 : Cut := ⟨35500,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn011 : WormCoverage.split cn011.box 5 (2719696793371278) = some (cn0110.box,cn0111.box) := by decide +kernel
theorem arean011 : StrictCut cn011 :=
  CloudFourSplit.join cn011 cn0110 cn0111 5 (2719696793371278) splitn011 arean0110 arean0111
def cn01 : Cut := ⟨35500,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 3 (8159090380113834) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 3 (8159090380113834) splitn01 arean010 arean011
end FifthStrict.CloudFourTree35500
