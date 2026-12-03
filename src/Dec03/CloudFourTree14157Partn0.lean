import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14157
def cn0000 : Cut := ⟨14157,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0000 : AnnotatedLeaf := [⟨⟨8801212831151998,[0, 9, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3498981950222317,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40620450562466104,[0, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19136948694087515,[0, 9, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn0000 : CornerProof.Search := .done
theorem checkn0000 : CornerKernel.rawCheck fn0000 tn0000 cn0000.box = true := by decide +kernel
theorem arean0000 : StrictCut cn0000 := physical cn0000 fn0000 tn0000 checkn0000
def cn00010 : Cut := ⟨14157,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn00010 : AnnotatedLeaf := [⟨⟨8680994535212,[0, 2, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6933670079754435,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6115808316155559,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨41626699628048532,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17372735019434195,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn00010 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
theorem checkn00010 : CornerKernel.rawCheck fn00010 tn00010 cn00010.box = true := by decide +kernel
theorem arean00010 : StrictCut cn00010 := physical cn00010 fn00010 tn00010 checkn00010
def cn00011 : Cut := ⟨14157,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn00011 : AnnotatedLeaf := [⟨⟨10587788694270645,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3997945329101774,[0, 2, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8945798609627504,[0, 5, 10, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6754493165941035,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨41771568238986974,[0, 9, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn00011 : CornerProof.Search := .done
theorem checkn00011 : CornerKernel.rawCheck fn00011 tn00011 cn00011.box = true := by decide +kernel
theorem arean00011 : StrictCut cn00011 := physical cn00011 fn00011 tn00011 checkn00011
def cn0001 : Cut := ⟨14157,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0001 : WormCoverage.split cn0001.box 7 (2719696793371278) = some (cn00010.box,cn00011.box) := by decide +kernel
theorem arean0001 : StrictCut cn0001 :=
  CloudFourSplit.join cn0001 cn00010 cn00011 7 (2719696793371278) splitn0001 arean00010 arean00011
def cn000 : Cut := ⟨14157,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn000 : WormCoverage.split cn000.box 3 (13598483966856391) = some (cn0000.box,cn0001.box) := by decide +kernel
theorem arean000 : StrictCut cn000 :=
  CloudFourSplit.join cn000 cn0000 cn0001 3 (13598483966856391) splitn000 arean0000 arean0001
def cn001 : Cut := ⟨14157,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨18152923685585159,[0, 9, 2, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13073529622483308,[0, 2, 5, 1, 7, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1168611685420635,[0, 2, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨37717897135251997,[5, 10, 3, 7, 0]⟩,.terminal⟩,⟨⟨1944631909186834,[0, 9, 2, 5, 3, 7, 4, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn001 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨14157,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 5 (8159090380113834) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 5 (8159090380113834) splitn00 arean000 arean001
def cn01 : Cut := ⟨14157,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨29992256241706391,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13596550301320383,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19656057491122510,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8812730003778649,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨14157,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 0 (66026219018932111) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 0 (66026219018932111) splitn0 arean00 arean01
end FifthStrict.CloudFourTree14157
