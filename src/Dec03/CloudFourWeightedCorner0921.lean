import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0921
def c17403 : Cut := ⟨17403,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f17403 : AnnotatedLeaf := [⟨⟨33573350627082113,[0, 9, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10858035595208506,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27626207815637316,[0, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17403 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)) .done))
def c17419 : Cut := ⟨17419,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f17419 : AnnotatedLeaf := [⟨⟨60253787100646501,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2567220258256043,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9236586679025391,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t17419 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done)))
def c18505 : Cut := ⟨18505,[(61310060517579817,63668139768255964),(330720614907329582,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]⟩
def f18505 : AnnotatedLeaf := [⟨⟨51912239398438852,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14396589915252809,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5748764724236273,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18505 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (2,1) (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done)) .done) .done) .done)
def c18574 : Cut := ⟨18574,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18574 : AnnotatedLeaf := [⟨⟨18458912223441954,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20385908036488005,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33212773777997975,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t18574 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (1,0) (.branch (0,3) (.branch (1,1) (.branch (0,1) .done .done) .done) .done) .done) .done))
def c18955 : Cut := ⟨18955,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f18955 : AnnotatedLeaf := [⟨⟨3097841070806921,[2, 3, 11, 7, 0, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨23003548025102252,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨45956204942018762,[2, 3, 11, 7, 0]⟩,.terminal⟩]
def t18955 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) (.branch (2,0) (.branch (1,3) .done .done) .done) .done) .done)) .done)
def c18979 : Cut := ⟨18979,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-4305441243766195,-14153552620929)]⟩
def f18979 : AnnotatedLeaf := [⟨⟨15691951989450070,[5, 1, 11, 0, 9]⟩,.terminal⟩,⟨⟨20652488276165457,[0, 9, 5, 11, 4]⟩,.terminal⟩,⟨⟨35713153772312407,[0, 8, 2, 11, 7]⟩,.terminal⟩]
def t18979 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done)) .done)
def c19054 : Cut := ⟨19054,[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(377886596381522,4305441243766194)]⟩
def f19054 : AnnotatedLeaf := [⟨⟨6210006464536961,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨49862893609768883,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15984693963622091,[7, 0, 2, 3, 10, 1, 6, 4]⟩,.terminal⟩]
def t19054 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (1,3) .done .done))))) .done)
def c19058 : Cut := ⟨19058,[(9432317002704587,18864634005409174),(113187804032455044,141484755040568805),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,2152720621883097)]⟩
def f19058 : AnnotatedLeaf := [⟨⟨1119290351971901,[2, 3, 1, 11, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨66828938721614416,[2, 10, 1, 11, 4, 12, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4109364964341618,[4, 0, 2, 10, 1]⟩,.terminal⟩]
def t19058 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (2,0) .done (.branch (0,2) (.branch (2,2) (.branch (0,0) .done .done) .done) .done))) .done)
def cuts : List Cut := [c17403,c17419,c18505,c18574,c18955,c18979,c19054,c19058]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17403,t17403,c17403.box),(f17419,t17419,c17419.box),(f18505,t18505,c18505.box),(f18574,t18574,c18574.box),(f18955,t18955,c18955.box),(f18979,t18979,c18979.box),(f19054,t19054,c19054.box),(f19058,t19058,c19058.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17403 : FifthStrict.CornerKernel.rawCheck f17403 t17403 c17403.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17403 : StrictCut c17403 := physical c17403 f17403 t17403 check17403
theorem check17419 : FifthStrict.CornerKernel.rawCheck f17419 t17419 c17419.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17419 : StrictCut c17419 := physical c17419 f17419 t17419 check17419
theorem check18505 : FifthStrict.CornerKernel.rawCheck f18505 t18505 c18505.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18505 : StrictCut c18505 := physical c18505 f18505 t18505 check18505
theorem check18574 : FifthStrict.CornerKernel.rawCheck f18574 t18574 c18574.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18574 : StrictCut c18574 := physical c18574 f18574 t18574 check18574
theorem check18955 : FifthStrict.CornerKernel.rawCheck f18955 t18955 c18955.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18955 : StrictCut c18955 := physical c18955 f18955 t18955 check18955
theorem check18979 : FifthStrict.CornerKernel.rawCheck f18979 t18979 c18979.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18979 : StrictCut c18979 := physical c18979 f18979 t18979 check18979
theorem check19054 : FifthStrict.CornerKernel.rawCheck f19054 t19054 c19054.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19054 : StrictCut c19054 := physical c19054 f19054 t19054 check19054
theorem check19058 : FifthStrict.CornerKernel.rawCheck f19058 t19058 c19058.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19058 : StrictCut c19058 := physical c19058 f19058 t19058 check19058
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17403
  · exact area17419
  · exact area18505
  · exact area18574
  · exact area18955
  · exact area18979
  · exact area19054
  · exact area19058
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0921
