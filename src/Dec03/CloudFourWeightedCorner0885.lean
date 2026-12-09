import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0885
def c8956 : Cut := ⟨8956,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f8956 : AnnotatedLeaf := [⟨⟨8328695797965419,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18115394937688702,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨7408295502407681,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6238261832426301,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16858467159172172,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15108478808267658,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t8956 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (2,2) (.branch (0,1) .done .done) .done) (.branch (0,0) .done .done)))
def c9458 : Cut := ⟨9458,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,10611356628042660),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f9458 : AnnotatedLeaf := [⟨⟨21671453272303916,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10200065742487576,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10640177746258145,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10446131833660776,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12725004045714044,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨6374761397503476,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t9458 : CornerProof.Search := (.branch (0,3) (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done (.branch (1,1) .done .done))) .done) .done)
def c9638 : Cut := ⟨9638,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9638 : AnnotatedLeaf := [⟨⟨25384125375469521,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨1817946154254114,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨4229830845824395,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10047982992075775,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14123074478314102,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 9 .terminal)⟩,⟨⟨16454634191990026,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9638 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done) .done)
def c10165 : Cut := ⟨10165,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10165 : AnnotatedLeaf := [⟨⟨18056023281197910,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8043065828224282,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7010852467993412,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19025186318766237,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11374566827809552,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8547899313936539,[0, 2, 1, 5, 12]⟩,.terminal⟩]
def t10165 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (0,0) .done .done)))))
def c10179 : Cut := ⟨10179,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10179 : AnnotatedLeaf := [⟨⟨12238601030793012,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨13326738435992257,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13109967287400811,[9, 2, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨1474221345922200,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21834658556487710,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10073407381331944,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10179 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done))) .done)
def c10440 : Cut := ⟨10440,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f10440 : AnnotatedLeaf := [⟨⟨2320182038081677,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨466661119890685,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨50511855326486350,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1542832495820666,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.cut 2 8 true (.side 7 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12444343463931204,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4771719593717350,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t10440 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done))) .done)
def c10781 : Cut := ⟨10781,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10781 : AnnotatedLeaf := [⟨⟨12484897994743807,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3172652057645444,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6472625704742774,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27591362736306975,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3352287748651556,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18983767795837378,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10781 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done))) .done)
def c10965 : Cut := ⟨10965,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f10965 : AnnotatedLeaf := [⟨⟨6713844619207605,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17626834001760415,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10434308119227875,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22592682806653842,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5936178311763204,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8753746179314993,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10965 : CornerProof.Search := (.branch (2,3) (.branch (2,2) (.branch (0,3) .done .done) .done) (.branch (2,2) (.branch (0,3) .done .done) .done))
def cuts : List Cut := [c8956,c9458,c9638,c10165,c10179,c10440,c10781,c10965]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8956,t8956,c8956.box),(f9458,t9458,c9458.box),(f9638,t9638,c9638.box),(f10165,t10165,c10165.box),(f10179,t10179,c10179.box),(f10440,t10440,c10440.box),(f10781,t10781,c10781.box),(f10965,t10965,c10965.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8956 : FifthStrict.CornerKernel.rawCheck f8956 t8956 c8956.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8956 : StrictCut c8956 := physical c8956 f8956 t8956 check8956
theorem check9458 : FifthStrict.CornerKernel.rawCheck f9458 t9458 c9458.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9458 : StrictCut c9458 := physical c9458 f9458 t9458 check9458
theorem check9638 : FifthStrict.CornerKernel.rawCheck f9638 t9638 c9638.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9638 : StrictCut c9638 := physical c9638 f9638 t9638 check9638
theorem check10165 : FifthStrict.CornerKernel.rawCheck f10165 t10165 c10165.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10165 : StrictCut c10165 := physical c10165 f10165 t10165 check10165
theorem check10179 : FifthStrict.CornerKernel.rawCheck f10179 t10179 c10179.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10179 : StrictCut c10179 := physical c10179 f10179 t10179 check10179
theorem check10440 : FifthStrict.CornerKernel.rawCheck f10440 t10440 c10440.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10440 : StrictCut c10440 := physical c10440 f10440 t10440 check10440
theorem check10781 : FifthStrict.CornerKernel.rawCheck f10781 t10781 c10781.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10781 : StrictCut c10781 := physical c10781 f10781 t10781 check10781
theorem check10965 : FifthStrict.CornerKernel.rawCheck f10965 t10965 c10965.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10965 : StrictCut c10965 := physical c10965 f10965 t10965 check10965
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8956
  · exact area9458
  · exact area9638
  · exact area10165
  · exact area10179
  · exact area10440
  · exact area10781
  · exact area10965
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0885
