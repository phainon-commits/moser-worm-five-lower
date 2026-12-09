import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1048
def c26312 : Cut := ⟨26312,[(0,1179039625338073),(124683440379501259,125567720098504814),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(378599966562498,4305441243766194)]⟩
def f26312 : AnnotatedLeaf := [⟨⟨11507093376205919,[4, 7, 0, 2, 8, 5, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨31466670443742686,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22897834058165750,[7, 0, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6185996159813579,[4, 7, 9, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t26312 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done) (.branch (2,0) (.branch (0,3) .done (.branch (1,3) (.branch (2,2) (.branch (1,1) .done (.branch (0,0) .done .done)) .done) .done)) .done))
def c28941 : Cut := ⟨28941,[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17029530446266333,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f28941 : AnnotatedLeaf := [⟨⟨17988071042521128,[4, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43747464106500989,[0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨708337030089531,[4, 9, 5, 6, 10, 1, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9613721858816286,[4, 5, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t28941 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) (.branch (1,3) .done .done))))) .done) (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done)))
def c2440 : Cut := ⟨2440,[(66026219018932111,68384298269608258),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2440 : AnnotatedLeaf := [⟨⟨16278035529034101,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20010849700672471,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6536955259462696,[0, 5, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18356961392402203,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10874792156356462,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t2440 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,0) (.branch (1,1) .done .done) (.branch (1,1) .done .done)) .done)) (.branch (1,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done))
def c2501 : Cut := ⟨2501,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(7074237752028440,10611356628042660),(-2719696793371279,0),(12916323731298582,15069044353181679),(-8159090380113836,0),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]⟩
def f2501 : AnnotatedLeaf := [⟨⟨5851299654133295,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15609668341954250,[0, 8, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1202625247707140,[0, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5963380053512521,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨43430620740620727,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2501 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done) (.branch (0,3) (.branch (2,0) (.branch (2,1) (.branch (1,2) (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done) .done) .done) .done))
def c12529 : Cut := ⟨12529,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,8610882487532388)]⟩
def f12529 : AnnotatedLeaf := [⟨⟨14135802169387284,[2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18202848141095991,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8206556230516092,[9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6319323311069644,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25193064185858922,[2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t12529 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) (.branch (1,0) (.branch (1,3) .done (.branch (2,3) (.branch (2,0) .done .done) .done)) (.branch (1,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done))))
def c13133 : Cut := ⟨13133,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f13133 : AnnotatedLeaf := [⟨⟨19472775830152903,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21909360570334578,[0, 9, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14653887983896671,[0, 9, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5336550610631022,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10685019042912760,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t13133 : CornerProof.Search := (.branch (0,0) (.branch (1,0) (.branch (2,0) (.branch (1,3) .done .done) (.branch (2,3) .done .done)) (.branch (2,3) (.branch (2,0) .done .done) .done)) (.branch (1,0) (.branch (1,3) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done))
def c19181 : Cut := ⟨19181,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]⟩
def f19181 : AnnotatedLeaf := [⟨⟨8575937076439784,[0, 9, 2, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨18113468766142474,[0, 9, 8, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨32831343749429637,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2317201808049862,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10219642637866176,[2, 10, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t19181 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (1,0) (.branch (0,3) (.branch (0,2) (.branch (2,0) .done .done) .done) (.branch (2,3) (.branch (0,2) .done .done) .done)) (.branch (0,1) .done .done))) .done)) .done)
def c27520 : Cut := ⟨27520,[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-15410706155888456,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27520 : AnnotatedLeaf := [⟨⟨6883381084825076,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨46254298922228449,[5, 6, 10, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9280858946140747,[4, 0, 9, 2, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3402180642986092,[4, 5, 6, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6236874441747569,[5, 6, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t27520 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (1,1) (.branch (0,3) .done (.branch (0,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)) (.branch (0,0) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))) .done) .done)
def cuts : List Cut := [c26312,c28941,c2440,c2501,c12529,c13133,c19181,c27520]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26312,t26312,c26312.box),(f28941,t28941,c28941.box),(f2440,t2440,c2440.box),(f2501,t2501,c2501.box),(f12529,t12529,c12529.box),(f13133,t13133,c13133.box),(f19181,t19181,c19181.box),(f27520,t27520,c27520.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26312 : FifthStrict.CornerKernel.rawCheck f26312 t26312 c26312.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26312 : StrictCut c26312 := physical c26312 f26312 t26312 check26312
theorem check28941 : FifthStrict.CornerKernel.rawCheck f28941 t28941 c28941.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28941 : StrictCut c28941 := physical c28941 f28941 t28941 check28941
theorem check2440 : FifthStrict.CornerKernel.rawCheck f2440 t2440 c2440.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2440 : StrictCut c2440 := physical c2440 f2440 t2440 check2440
theorem check2501 : FifthStrict.CornerKernel.rawCheck f2501 t2501 c2501.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2501 : StrictCut c2501 := physical c2501 f2501 t2501 check2501
theorem check12529 : FifthStrict.CornerKernel.rawCheck f12529 t12529 c12529.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12529 : StrictCut c12529 := physical c12529 f12529 t12529 check12529
theorem check13133 : FifthStrict.CornerKernel.rawCheck f13133 t13133 c13133.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13133 : StrictCut c13133 := physical c13133 f13133 t13133 check13133
theorem check19181 : FifthStrict.CornerKernel.rawCheck f19181 t19181 c19181.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19181 : StrictCut c19181 := physical c19181 f19181 t19181 check19181
theorem check27520 : FifthStrict.CornerKernel.rawCheck f27520 t27520 c27520.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27520 : StrictCut c27520 := physical c27520 f27520 t27520 check27520
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26312
  · exact area28941
  · exact area2440
  · exact area2501
  · exact area12529
  · exact area13133
  · exact area19181
  · exact area27520
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1048
