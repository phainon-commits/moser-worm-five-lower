import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0896
def c28621 : Cut := ⟨28621,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f28621 : AnnotatedLeaf := [⟨⟨10474308164843765,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14863666606151978,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6501611592549456,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8882798528873553,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21151644870103102,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10183564275406078,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28621 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done))))
def c28628 : Cut := ⟨28628,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,10611356628042660),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f28628 : AnnotatedLeaf := [⟨⟨11756001839726446,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨923329364697785,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5816954338683839,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨19849940337384572,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24845404236966835,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8865963920468455,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28628 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (2,1) .done (.branch (2,2) (.branch (0,3) .done .done) .done)) .done) .done)
def c28862 : Cut := ⟨28862,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28862 : AnnotatedLeaf := [⟨⟨2105970449610794,[0, 9, 6, 2, 1, 3, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨508060297843762,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10611904014294229,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3299695504784065,[6, 2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨24151982144188821,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31379981627206262,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t28862 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)))
def c28987 : Cut := ⟨28987,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f28987 : AnnotatedLeaf := [⟨⟨19110724087123273,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8168355609444470,[0, 8, 5, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3048665143436449,[0, 9, 5, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3396041905636590,[0, 9, 5, 1, 4]⟩,.terminal⟩,⟨⟨18346929948158877,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19986877344128274,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28987 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done .done)))))
def c29062 : Cut := ⟨29062,[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2209753644614163,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def f29062 : AnnotatedLeaf := [⟨⟨7798089111800813,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4737423061259058,[0, 9, 5, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23988100020706904,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22886390784931535,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨7302695098345098,[0, 2, 10, 3, 7, 12]⟩,.terminal⟩,⟨⟨5344895960884525,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t29062 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)))
def c29063 : Cut := ⟨29063,[(61310060517579817,62489100142917890),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def f29063 : AnnotatedLeaf := [⟨⟨7798089111800813,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4737423061259058,[0, 9, 5, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23988100020706904,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22886390784931535,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨7302695098345098,[0, 2, 10, 3, 7, 12]⟩,.terminal⟩,⟨⟨5344895960884525,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t29063 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (2,3) .done .done)))) .done)
def c29470 : Cut := ⟨29470,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29470 : AnnotatedLeaf := [⟨⟨11695999697343845,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6352925136263817,[9, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26362166367322174,[0, 6, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨7694240067561322,[2, 7, 1, 11, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4586716692998959,[9, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15365546076437817,[9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29470 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done (.branch (1,3) .done .done)))))
def c29586 : Cut := ⟨29586,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]⟩
def f29586 : AnnotatedLeaf := [⟨⟨3326708812625278,[9, 6, 2, 7, 10, 1, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨2839495641935877,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨11581826673376164,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨18411620248014109,[9, 2, 7, 10, 1, 3, 8, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨25498429353469695,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10399513308506810,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29586 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done)))) .done)
def cuts : List Cut := [c28621,c28628,c28862,c28987,c29062,c29063,c29470,c29586]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28621,t28621,c28621.box),(f28628,t28628,c28628.box),(f28862,t28862,c28862.box),(f28987,t28987,c28987.box),(f29062,t29062,c29062.box),(f29063,t29063,c29063.box),(f29470,t29470,c29470.box),(f29586,t29586,c29586.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28621 : FifthStrict.CornerKernel.rawCheck f28621 t28621 c28621.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28621 : StrictCut c28621 := physical c28621 f28621 t28621 check28621
theorem check28628 : FifthStrict.CornerKernel.rawCheck f28628 t28628 c28628.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28628 : StrictCut c28628 := physical c28628 f28628 t28628 check28628
theorem check28862 : FifthStrict.CornerKernel.rawCheck f28862 t28862 c28862.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28862 : StrictCut c28862 := physical c28862 f28862 t28862 check28862
theorem check28987 : FifthStrict.CornerKernel.rawCheck f28987 t28987 c28987.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28987 : StrictCut c28987 := physical c28987 f28987 t28987 check28987
theorem check29062 : FifthStrict.CornerKernel.rawCheck f29062 t29062 c29062.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29062 : StrictCut c29062 := physical c29062 f29062 t29062 check29062
theorem check29063 : FifthStrict.CornerKernel.rawCheck f29063 t29063 c29063.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29063 : StrictCut c29063 := physical c29063 f29063 t29063 check29063
theorem check29470 : FifthStrict.CornerKernel.rawCheck f29470 t29470 c29470.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29470 : StrictCut c29470 := physical c29470 f29470 t29470 check29470
theorem check29586 : FifthStrict.CornerKernel.rawCheck f29586 t29586 c29586.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29586 : StrictCut c29586 := physical c29586 f29586 t29586 check29586
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28621
  · exact area28628
  · exact area28862
  · exact area28987
  · exact area29062
  · exact area29063
  · exact area29470
  · exact area29586
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0896
