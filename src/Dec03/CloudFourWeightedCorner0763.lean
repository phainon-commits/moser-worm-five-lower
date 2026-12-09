import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0763
def c6437 : Cut := ⟨6437,[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6437 : AnnotatedLeaf := [⟨⟨13026782474523985,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨2896934983928924,[4, 12, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12281474206143067,[2, 6, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12383289496848432,[8, 0, 2, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10362925344558112,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21106187531925413,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6437 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done))
def c6854 : Cut := ⟨6854,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6854 : AnnotatedLeaf := [⟨⟨11273529493537517,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1635601605748518,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11844022292358024,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10162713978204789,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2078947050379696,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨35062779617699388,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t6854 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (2,1) (.branch (1,3) .done .done) .done) .done))
def c6894 : Cut := ⟨6894,[(61310060517579817,63668139768255964),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f6894 : AnnotatedLeaf := [⟨⟨20738292606386670,[0, 9, 8, 2, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6663789025539413,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨192517210932371,[0, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13616045424945796,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13025714017545304,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17821235752578379,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6894 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done))
def c7119 : Cut := ⟨7119,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9556041051825618),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7119 : AnnotatedLeaf := [⟨⟨4698054682986812,[4, 0, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨3831340825809438,[4, 0, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12182025502998690,[4, 0, 7, 2, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14637204345033882,[4, 9, 8, 1, 6]⟩,.terminal⟩,⟨⟨23269522453583079,[8, 10, 1, 6, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13439446227516033,[8, 10, 1, 11, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t7119 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c7381 : Cut := ⟨7381,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f7381 : AnnotatedLeaf := [⟨⟨2830542990279822,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10980799253479795,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11758251333697122,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12367442230479641,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32505128356696020,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨1615429873295532,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t7381 : CornerProof.Search := (.branch (0,0) .done (.branch (2,1) .done (.branch (1,3) (.branch (1,1) .done .done) .done)))
def c7700 : Cut := ⟨7700,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7700 : AnnotatedLeaf := [⟨⟨20870209957133297,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4574032399294495,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9808554433976322,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17912007352397075,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14547861301655621,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4344928593471125,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t7700 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c8599 : Cut := ⟨8599,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8599 : AnnotatedLeaf := [⟨⟨16603647295302462,[2, 1, 11, 7, 4, 0]⟩,.terminal⟩,⟨⟨8746513542428624,[2, 1, 11, 7, 12, 9]⟩,.terminal⟩,⟨⟨3727450348453375,[0, 5, 6, 10, 1, 12]⟩,.terminal⟩,⟨⟨2036824268496404,[9, 5, 10, 1, 12]⟩,.terminal⟩,⟨⟨27088754433060008,[2, 10, 1, 4, 9]⟩,.terminal⟩,⟨⟨13854404150187060,[5, 6, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8599 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) (.branch (0,1) .done .done) .done)))
def c8730 : Cut := ⟨8730,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f8730 : AnnotatedLeaf := [⟨⟨15429084733478204,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7229721796402136,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7133018775820980,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11841881665567917,[0, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21338657219794785,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9085229846863911,[0, 9, 7, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t8730 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) .done .done))))
def cuts : List Cut := [c6437,c6854,c6894,c7119,c7381,c7700,c8599,c8730]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6437,t6437,c6437.box),(f6854,t6854,c6854.box),(f6894,t6894,c6894.box),(f7119,t7119,c7119.box),(f7381,t7381,c7381.box),(f7700,t7700,c7700.box),(f8599,t8599,c8599.box),(f8730,t8730,c8730.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6437 : FifthStrict.CornerKernel.rawCheck f6437 t6437 c6437.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6437 : StrictCut c6437 := physical c6437 f6437 t6437 check6437
theorem check6854 : FifthStrict.CornerKernel.rawCheck f6854 t6854 c6854.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6854 : StrictCut c6854 := physical c6854 f6854 t6854 check6854
theorem check6894 : FifthStrict.CornerKernel.rawCheck f6894 t6894 c6894.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6894 : StrictCut c6894 := physical c6894 f6894 t6894 check6894
theorem check7119 : FifthStrict.CornerKernel.rawCheck f7119 t7119 c7119.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7119 : StrictCut c7119 := physical c7119 f7119 t7119 check7119
theorem check7381 : FifthStrict.CornerKernel.rawCheck f7381 t7381 c7381.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7381 : StrictCut c7381 := physical c7381 f7381 t7381 check7381
theorem check7700 : FifthStrict.CornerKernel.rawCheck f7700 t7700 c7700.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7700 : StrictCut c7700 := physical c7700 f7700 t7700 check7700
theorem check8599 : FifthStrict.CornerKernel.rawCheck f8599 t8599 c8599.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8599 : StrictCut c8599 := physical c8599 f8599 t8599 check8599
theorem check8730 : FifthStrict.CornerKernel.rawCheck f8730 t8730 c8730.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8730 : StrictCut c8730 := physical c8730 f8730 t8730 check8730
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6437
  · exact area6854
  · exact area6894
  · exact area7119
  · exact area7381
  · exact area7700
  · exact area8599
  · exact area8730
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0763
