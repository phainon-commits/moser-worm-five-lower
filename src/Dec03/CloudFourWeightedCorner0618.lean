import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0618
def c19558 : Cut := ⟨19558,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,0)]⟩
def f19558 : AnnotatedLeaf := [⟨⟨21633496142010903,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23730940158528407,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6840990964463469,[6, 2, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨8282425455105845,[0, 6, 2, 7, 1, 3, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10349434577687143,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1220306740132167,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 10 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩]
def t19558 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c19603 : Cut := ⟨19603,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f19603 : AnnotatedLeaf := [⟨⟨2962847434289704,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨1813557992710338,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4447508266789115,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20791464172519340,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16727764195189784,[2, 7, 10, 1, 11, 3, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25314451976429651,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t19603 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done)))
def c19611 : Cut := ⟨19611,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f19611 : AnnotatedLeaf := [⟨⟨1759697461423081,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.rotate 6 .terminal)⟩,⟨⟨14240968123974444,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15472296720401731,[4, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11780080665627673,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13876160773909147,[0, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14928390292591857,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t19611 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) (.branch (2,3) .done .done))
def c19640 : Cut := ⟨19640,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f19640 : AnnotatedLeaf := [⟨⟨12043823577262368,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨31256849290903893,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8578888339318796,[2, 7, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4469993046375116,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12012128612179222,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3695911171888538,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19640 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c19676 : Cut := ⟨19676,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,10611356628042660),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f19676 : AnnotatedLeaf := [⟨⟨908781224691904,[2, 10, 1, 8, 4, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨1535669250397356,[6, 2, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨321375284142089,[2, 7, 1, 8, 4, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨52818891465342124,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨12531612488128133,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨3941264325226327,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t19676 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)
def c19677 : Cut := ⟨19677,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f19677 : AnnotatedLeaf := [⟨⟨14242122356756712,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨13390623172330070,[9, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨10065214855161988,[6, 2, 10, 1, 8, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨13084713753711529,[6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17966200265693924,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3308719634273709,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩]
def t19677 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))
def c20344 : Cut := ⟨20344,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-2719696793371279),(-6458161865649292,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f20344 : AnnotatedLeaf := [⟨⟨28841257262549733,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨14864711369208979,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨230442707979527,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4471171913084749,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4134942820286640,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19515067964818306,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20344 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c20355 : Cut := ⟨20355,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f20355 : AnnotatedLeaf := [⟨⟨16946342692138118,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4170040917286067,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25286316656491978,[2, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6400108016494288,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6468365076849873,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12786420678667609,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20355 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def cuts : List Cut := [c19558,c19603,c19611,c19640,c19676,c19677,c20344,c20355]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19558,t19558,c19558.box),(f19603,t19603,c19603.box),(f19611,t19611,c19611.box),(f19640,t19640,c19640.box),(f19676,t19676,c19676.box),(f19677,t19677,c19677.box),(f20344,t20344,c20344.box),(f20355,t20355,c20355.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19558 : FifthStrict.CornerKernel.rawCheck f19558 t19558 c19558.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19558 : StrictCut c19558 := physical c19558 f19558 t19558 check19558
theorem check19603 : FifthStrict.CornerKernel.rawCheck f19603 t19603 c19603.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19603 : StrictCut c19603 := physical c19603 f19603 t19603 check19603
theorem check19611 : FifthStrict.CornerKernel.rawCheck f19611 t19611 c19611.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19611 : StrictCut c19611 := physical c19611 f19611 t19611 check19611
theorem check19640 : FifthStrict.CornerKernel.rawCheck f19640 t19640 c19640.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19640 : StrictCut c19640 := physical c19640 f19640 t19640 check19640
theorem check19676 : FifthStrict.CornerKernel.rawCheck f19676 t19676 c19676.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19676 : StrictCut c19676 := physical c19676 f19676 t19676 check19676
theorem check19677 : FifthStrict.CornerKernel.rawCheck f19677 t19677 c19677.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19677 : StrictCut c19677 := physical c19677 f19677 t19677 check19677
theorem check20344 : FifthStrict.CornerKernel.rawCheck f20344 t20344 c20344.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20344 : StrictCut c20344 := physical c20344 f20344 t20344 check20344
theorem check20355 : FifthStrict.CornerKernel.rawCheck f20355 t20355 c20355.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20355 : StrictCut c20355 := physical c20355 f20355 t20355 check20355
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19558
  · exact area19603
  · exact area19611
  · exact area19640
  · exact area19676
  · exact area19677
  · exact area20344
  · exact area20355
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0618
