import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0284
def c25994 : Cut := ⟨25994,[(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]⟩
def f25994 : AnnotatedLeaf := [⟨⟨17856515060740519,[4, 0, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22242184220902225,[4, 0, 2, 10, 1, 11, 3]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31958894756285191,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t25994 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c26064 : Cut := ⟨26064,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26064 : AnnotatedLeaf := [⟨⟨29700100239889087,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3834586299844906,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨38522907498193941,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26064 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done .done) .done)
def c26096 : Cut := ⟨26096,[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26096 : AnnotatedLeaf := [⟨⟨4853672496856536,[2, 7, 10, 11, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21863096064140120,[2, 7, 1, 8, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨45340825476931278,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t26096 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c26114 : Cut := ⟨26114,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,14958332363542030),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-48611494089866)]⟩
def f26114 : AnnotatedLeaf := [⟨⟨43191077778396482,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27600994242566092,[2, 7, 1, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨1265522016965360,[0, 6, 2, 7, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t26114 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c26125 : Cut := ⟨26125,[(56593902016227524,61310060517579817),(0,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f26125 : AnnotatedLeaf := [⟨⟨137803951506645,[0, 5, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨50318853478107737,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21600936608313552,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t26125 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c26134 : Cut := ⟨26134,[(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-13598483966856393),(-15069044353181680,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26134 : AnnotatedLeaf := [⟨⟨30480686176928717,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18682669499673794,[0, 2, 10, 1, 7, 12, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22894238361325424,[0, 2, 10, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t26134 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c26162 : Cut := ⟨26162,[(16506554754733027,17685594380071100),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f26162 : AnnotatedLeaf := [⟨⟨38056448245625301,[8, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20077527887007564,[9, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨13923617905295069,[2, 6, 10, 1, 7, 8, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26162 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c26163 : Cut := ⟨26163,[(16506554754733027,17685594380071100),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f26163 : AnnotatedLeaf := [⟨⟨38056448245625301,[8, 9, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20077527887007564,[9, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨13923617905295069,[2, 6, 10, 1, 7, 8, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26163 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c25994,c26064,c26096,c26114,c26125,c26134,c26162,c26163]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25994,t25994,c25994.box),(f26064,t26064,c26064.box),(f26096,t26096,c26096.box),(f26114,t26114,c26114.box),(f26125,t26125,c26125.box),(f26134,t26134,c26134.box),(f26162,t26162,c26162.box),(f26163,t26163,c26163.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25994 : FifthStrict.CornerKernel.rawCheck f25994 t25994 c25994.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25994 : StrictCut c25994 := physical c25994 f25994 t25994 check25994
theorem check26064 : FifthStrict.CornerKernel.rawCheck f26064 t26064 c26064.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26064 : StrictCut c26064 := physical c26064 f26064 t26064 check26064
theorem check26096 : FifthStrict.CornerKernel.rawCheck f26096 t26096 c26096.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26096 : StrictCut c26096 := physical c26096 f26096 t26096 check26096
theorem check26114 : FifthStrict.CornerKernel.rawCheck f26114 t26114 c26114.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26114 : StrictCut c26114 := physical c26114 f26114 t26114 check26114
theorem check26125 : FifthStrict.CornerKernel.rawCheck f26125 t26125 c26125.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26125 : StrictCut c26125 := physical c26125 f26125 t26125 check26125
theorem check26134 : FifthStrict.CornerKernel.rawCheck f26134 t26134 c26134.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26134 : StrictCut c26134 := physical c26134 f26134 t26134 check26134
theorem check26162 : FifthStrict.CornerKernel.rawCheck f26162 t26162 c26162.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26162 : StrictCut c26162 := physical c26162 f26162 t26162 check26162
theorem check26163 : FifthStrict.CornerKernel.rawCheck f26163 t26163 c26163.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26163 : StrictCut c26163 := physical c26163 f26163 t26163 check26163
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25994
  · exact area26064
  · exact area26096
  · exact area26114
  · exact area26125
  · exact area26134
  · exact area26162
  · exact area26163
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0284
