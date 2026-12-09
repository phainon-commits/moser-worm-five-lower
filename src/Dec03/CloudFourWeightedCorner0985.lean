import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0985
def c30850 : Cut := ⟨30850,[(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-2690900777353873,-2152720621883098)]⟩
def f30850 : AnnotatedLeaf := [⟨⟨24798773389964289,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27910450380419780,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19348370267543865,[0, 9, 8, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t30850 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,1) (.branch (0,3) .done .done) .done) .done))) .done))
def c31098 : Cut := ⟨31098,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31098 : AnnotatedLeaf := [⟨⟨16803852835153382,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨29614707739556094,[2, 7, 10, 1, 8, 5, 4, 12, 0, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25639033463218459,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31098 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,0) .done (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done))) .done))
def c31277 : Cut := ⟨31277,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,679924198342819),(-2152720621883098,-538180155470775)]⟩
def f31277 : AnnotatedLeaf := [⟨⟨13407589204903894,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9028654475423379,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨49621350357600661,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31277 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (2,0) (.branch (1,3) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done) .done) .done))
def c31551 : Cut := ⟨31551,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f31551 : AnnotatedLeaf := [⟨⟨20507033413808282,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27146816595985142,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24403744028134511,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31551 : CornerProof.Search := (.branch (2,3) (.branch (1,3) (.branch (1,0) (.branch (0,3) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)) .done) .done) .done)
def c32007 : Cut := ⟨32007,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(13598483966856391,16318180760227669),(-12204335614976744,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292)]⟩
def f32007 : AnnotatedLeaf := [⟨⟨27006619080092717,[0, 9, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨5896102688205476,[0, 9, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39154872269629741,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t32007 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done (.branch (2,0) .done .done)) (.branch (2,0) (.branch (0,0) .done .done) .done))))
def c32108 : Cut := ⟨32108,[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f32108 : AnnotatedLeaf := [⟨⟨24708383046966419,[4, 9, 5, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27507091784833820,[4, 0, 9, 2, 1, 11, 7]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19842119206127695,[4, 8, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t32108 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,3) (.branch (2,0) .done (.branch (1,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)) .done) .done) .done)
def c32279 : Cut := ⟨32279,[(63668139768255964,66026219018932111),(99039328528398163,102576447404412383),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f32279 : AnnotatedLeaf := [⟨⟨13986381020374445,[0, 8, 2, 12, 1, 7]⟩,.terminal⟩,⟨⟨24482512825904605,[0, 8, 2, 3, 7]⟩,.terminal⟩,⟨⟨33588700191648884,[2, 1, 4, 0, 8]⟩,.terminal⟩]
def t32279 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))) .done))
def c32527 : Cut := ⟨32527,[(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(3537118876014220,14148475504056880),(0,1359848396685639),(3229080932824645,4305441243766194),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32527 : AnnotatedLeaf := [⟨⟨13828336378795117,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨40026351223443250,[0, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18202906435689568,[0, 9, 8, 2, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t32527 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (0,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done) .done)) .done)
def cuts : List Cut := [c30850,c31098,c31277,c31551,c32007,c32108,c32279,c32527]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30850,t30850,c30850.box),(f31098,t31098,c31098.box),(f31277,t31277,c31277.box),(f31551,t31551,c31551.box),(f32007,t32007,c32007.box),(f32108,t32108,c32108.box),(f32279,t32279,c32279.box),(f32527,t32527,c32527.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30850 : FifthStrict.CornerKernel.rawCheck f30850 t30850 c30850.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30850 : StrictCut c30850 := physical c30850 f30850 t30850 check30850
theorem check31098 : FifthStrict.CornerKernel.rawCheck f31098 t31098 c31098.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31098 : StrictCut c31098 := physical c31098 f31098 t31098 check31098
theorem check31277 : FifthStrict.CornerKernel.rawCheck f31277 t31277 c31277.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31277 : StrictCut c31277 := physical c31277 f31277 t31277 check31277
theorem check31551 : FifthStrict.CornerKernel.rawCheck f31551 t31551 c31551.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31551 : StrictCut c31551 := physical c31551 f31551 t31551 check31551
theorem check32007 : FifthStrict.CornerKernel.rawCheck f32007 t32007 c32007.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32007 : StrictCut c32007 := physical c32007 f32007 t32007 check32007
theorem check32108 : FifthStrict.CornerKernel.rawCheck f32108 t32108 c32108.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32108 : StrictCut c32108 := physical c32108 f32108 t32108 check32108
theorem check32279 : FifthStrict.CornerKernel.rawCheck f32279 t32279 c32279.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32279 : StrictCut c32279 := physical c32279 f32279 t32279 check32279
theorem check32527 : FifthStrict.CornerKernel.rawCheck f32527 t32527 c32527.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32527 : StrictCut c32527 := physical c32527 f32527 t32527 check32527
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30850
  · exact area31098
  · exact area31277
  · exact area31551
  · exact area32007
  · exact area32108
  · exact area32279
  · exact area32527
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0985
