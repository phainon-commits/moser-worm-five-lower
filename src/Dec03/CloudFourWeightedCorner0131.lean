import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0131
def c30242 : Cut := ⟨30242,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(1359848396685639,2039772595028458),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30242 : AnnotatedLeaf := [⟨⟨3452251732298610,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37282347169817563,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨28824022858654454,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2498972277157306,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30242 : CornerProof.Search := (.branch (2,0) .done .done)
def c30299 : Cut := ⟨30299,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-10225422953944712,-9687242798473938),(0,679924198342819),(-2690900777353873,-1614540466412324)]⟩
def f30299 : AnnotatedLeaf := [⟨⟨3867074835211193,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨32979869799009337,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11640025862698341,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨23570623541009063,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30299 : CornerProof.Search := (.branch (1,1) .done .done)
def c30309 : Cut := ⟨30309,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4419507289228328,-4079545190056918),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30309 : AnnotatedLeaf := [⟨⟨36238285414605108,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13144293795852549,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18700927615667240,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3974087211803037,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t30309 : CornerProof.Search := (.branch (2,1) .done .done)
def c30322 : Cut := ⟨30322,[(4716158501352293,9432317002704587),(367860363105478894,396157314113592655),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(0,8610882487532388),(0,10878787173485113),(239051068220825,17070185340822532),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f30322 : AnnotatedLeaf := [⟨⟨13111129995628239,[9, 2, 1, 8, 12, 0]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16879012580672236,[9, 6, 3, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11399838878565101,[9, 6, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨30667612583062357,[9, 6, 1, 8, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t30322 : CornerProof.Search := (.branch (1,3) .done .done)
def c30323 : Cut := ⟨30323,[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,8610882487532388),(-10878787173485114,0),(4305441243766194,12916323731298582),(0,1359848396685639),(0,2152720621883097)]⟩
def f30323 : AnnotatedLeaf := [⟨⟨21735992737267896,[0, 9, 6, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21750639884407986,[4, 0, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8922566241449158,[0, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19648395174802893,[0, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30323 : CornerProof.Search := (.branch (1,0) .done .done)
def c30335 : Cut := ⟨30335,[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30335 : AnnotatedLeaf := [⟨⟨11259609096757756,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3558728857549124,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23251705541687149,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33987550541933905,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t30335 : CornerProof.Search := (.branch (2,1) .done .done)
def c30352 : Cut := ⟨30352,[(70742377520284405,73100456770960552),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-9149062643003164,-8610882487532389),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f30352 : AnnotatedLeaf := [⟨⟨12096945144066124,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10509097045858713,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13191778859296343,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36259772988706754,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30352 : CornerProof.Search := (.branch (2,1) .done .done)
def c30357 : Cut := ⟨30357,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-9687242798473938,-9149062643003164),(4759469388399736,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f30357 : AnnotatedLeaf := [⟨⟨19526510062244624,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28042242450920700,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2087396740037816,[0, 9, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22401444784724794,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30357 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c30242,c30299,c30309,c30322,c30323,c30335,c30352,c30357]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30242,t30242,c30242.box),(f30299,t30299,c30299.box),(f30309,t30309,c30309.box),(f30322,t30322,c30322.box),(f30323,t30323,c30323.box),(f30335,t30335,c30335.box),(f30352,t30352,c30352.box),(f30357,t30357,c30357.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30242 : FifthStrict.CornerKernel.rawCheck f30242 t30242 c30242.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30242 : StrictCut c30242 := physical c30242 f30242 t30242 check30242
theorem check30299 : FifthStrict.CornerKernel.rawCheck f30299 t30299 c30299.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30299 : StrictCut c30299 := physical c30299 f30299 t30299 check30299
theorem check30309 : FifthStrict.CornerKernel.rawCheck f30309 t30309 c30309.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30309 : StrictCut c30309 := physical c30309 f30309 t30309 check30309
theorem check30322 : FifthStrict.CornerKernel.rawCheck f30322 t30322 c30322.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30322 : StrictCut c30322 := physical c30322 f30322 t30322 check30322
theorem check30323 : FifthStrict.CornerKernel.rawCheck f30323 t30323 c30323.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30323 : StrictCut c30323 := physical c30323 f30323 t30323 check30323
theorem check30335 : FifthStrict.CornerKernel.rawCheck f30335 t30335 c30335.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30335 : StrictCut c30335 := physical c30335 f30335 t30335 check30335
theorem check30352 : FifthStrict.CornerKernel.rawCheck f30352 t30352 c30352.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30352 : StrictCut c30352 := physical c30352 f30352 t30352 check30352
theorem check30357 : FifthStrict.CornerKernel.rawCheck f30357 t30357 c30357.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30357 : StrictCut c30357 := physical c30357 f30357 t30357 check30357
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30242
  · exact area30299
  · exact area30309
  · exact area30322
  · exact area30323
  · exact area30335
  · exact area30352
  · exact area30357
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0131
