import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0952
def c16692 : Cut := ⟨16692,[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f16692 : AnnotatedLeaf := [⟨⟨10453418585800268,[10, 0, 6, 2, 1, 9, 3]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨982078353462472,[10, 0, 6, 2, 7, 1, 9, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9665453734958372,[0, 6, 2, 12, 1, 9, 8, 4, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23184992122362750,[0, 6, 2, 12, 1, 3, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27771651241344073,[0, 2, 7, 1, 8, 4, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16692 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,0) (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done) .done))
def c17173 : Cut := ⟨17173,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f17173 : AnnotatedLeaf := [⟨⟨22972787479895041,[4, 0, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨7464986382171457,[9, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18938557329144740,[2, 10, 1, 4, 7, 9]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13680555837083334,[2, 5, 1, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9000707009633362,[9, 8, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t17173 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) .done (.branch (1,0) (.branch (2,3) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done)))
def c17983 : Cut := ⟨17983,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f17983 : AnnotatedLeaf := [⟨⟨8115415335618724,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11202284121426055,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 8 .terminal)⟩,⟨⟨12862850727511758,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15253060857495285,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24623982995876111,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17983 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done)))
def c18224 : Cut := ⟨18224,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f18224 : AnnotatedLeaf := [⟨⟨13226569143580762,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨30580312285869616,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4932644449387968,[2, 10, 1, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨19842406571812718,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3475661587276870,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18224 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)) .done))
def c18257 : Cut := ⟨18257,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f18257 : AnnotatedLeaf := [⟨⟨18218820301494070,[5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7725730252687943,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19715610157949112,[4, 0, 9, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8803732973448401,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17593700352348407,[2, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t18257 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,3) .done .done) .done)))) .done)
def c18503 : Cut := ⟨18503,[(61310060517579817,63668139768255964),(311266461089251372,321877817717294032),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-12701384575194729,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f18503 : AnnotatedLeaf := [⟨⟨3989354338508141,[0, 6, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6071308926668846,[0, 2, 3, 5, 12]⟩,.terminal⟩,⟨⟨4329982475028443,[0, 6, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14025697156891013,[2, 10, 3, 4, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨43641251140831489,[0, 2, 3, 4, 12]⟩,.terminal⟩]
def t18503 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))) .done) .done)
def c19051 : Cut := ⟨19051,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(1076360310941548,4305441243766194)]⟩
def f19051 : AnnotatedLeaf := [⟨⟨11649447537233988,[4, 7, 0, 2, 8, 5, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2335697983633082,[9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17942373413418967,[0, 2, 8, 3, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨19709682536432754,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20420392567209143,[7, 0, 2, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t19051 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,2) (.branch (2,3) (.branch (1,3) .done .done) .done) .done))) .done)
def c19060 : Cut := ⟨19060,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-17198957305399892,-12916323731298583),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f19060 : AnnotatedLeaf := [⟨⟨6995312173986075,[0, 2, 1, 7, 10]⟩,.terminal⟩,⟨⟨6017282304387029,[0, 2, 12, 1, 7]⟩,.terminal⟩,⟨⟨5419302128084931,[2, 3, 1, 7, 0]⟩,.terminal⟩,⟨⟨5417836044276635,[11, 5, 1, 4]⟩,.terminal⟩,⟨⟨48207861387193263,[0, 2, 1, 7]⟩,.terminal⟩]
def t19060 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,2) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)) .done))
def cuts : List Cut := [c16692,c17173,c17983,c18224,c18257,c18503,c19051,c19060]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16692,t16692,c16692.box),(f17173,t17173,c17173.box),(f17983,t17983,c17983.box),(f18224,t18224,c18224.box),(f18257,t18257,c18257.box),(f18503,t18503,c18503.box),(f19051,t19051,c19051.box),(f19060,t19060,c19060.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16692 : FifthStrict.CornerKernel.rawCheck f16692 t16692 c16692.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16692 : StrictCut c16692 := physical c16692 f16692 t16692 check16692
theorem check17173 : FifthStrict.CornerKernel.rawCheck f17173 t17173 c17173.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17173 : StrictCut c17173 := physical c17173 f17173 t17173 check17173
theorem check17983 : FifthStrict.CornerKernel.rawCheck f17983 t17983 c17983.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17983 : StrictCut c17983 := physical c17983 f17983 t17983 check17983
theorem check18224 : FifthStrict.CornerKernel.rawCheck f18224 t18224 c18224.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18224 : StrictCut c18224 := physical c18224 f18224 t18224 check18224
theorem check18257 : FifthStrict.CornerKernel.rawCheck f18257 t18257 c18257.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18257 : StrictCut c18257 := physical c18257 f18257 t18257 check18257
theorem check18503 : FifthStrict.CornerKernel.rawCheck f18503 t18503 c18503.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18503 : StrictCut c18503 := physical c18503 f18503 t18503 check18503
theorem check19051 : FifthStrict.CornerKernel.rawCheck f19051 t19051 c19051.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19051 : StrictCut c19051 := physical c19051 f19051 t19051 check19051
theorem check19060 : FifthStrict.CornerKernel.rawCheck f19060 t19060 c19060.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19060 : StrictCut c19060 := physical c19060 f19060 t19060 check19060
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16692
  · exact area17173
  · exact area17983
  · exact area18224
  · exact area18257
  · exact area18503
  · exact area19051
  · exact area19060
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0952
