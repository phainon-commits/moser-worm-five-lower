import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0778
def c28088 : Cut := ⟨28088,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f28088 : AnnotatedLeaf := [⟨⟨2841725608298568,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨10931462932051501,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7510977069508570,[2, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16531303200270640,[0, 6, 2, 1, 11, 3, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11694111500149675,[9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22548013727648978,[4, 0, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t28088 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done) .done)
def c28147 : Cut := ⟨28147,[(56593902016227524,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28147 : AnnotatedLeaf := [⟨⟨18864605610325325,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨28685959398927915,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1091169082173896,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1199646889973124,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9608141925298629,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12608071131229044,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28147 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (0,3) .done .done))))
def c28354 : Cut := ⟨28354,[(61310060517579817,63668139768255964),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-10878787173485114,-8159090380113836),(-15069044353181680,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f28354 : AnnotatedLeaf := [⟨⟨31572354547262871,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4613156353633731,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10000682235669441,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7820472146064033,[0, 9, 2, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14672115744942099,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3378813010355757,[0, 9, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28354 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)
def c28592 : Cut := ⟨28592,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,10611356628042660),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f28592 : AnnotatedLeaf := [⟨⟨7958522398523427,[0, 6, 2, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨2082202900711962,[2, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨3756273678055196,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨30510987290423781,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7944132280806880,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19805475489406687,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t28592 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)
def c28601 : Cut := ⟨28601,[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f28601 : AnnotatedLeaf := [⟨⟨27113170977571401,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨686958478000242,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3027612652668192,[2, 7, 1, 11, 8, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1654206512951332,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24056777224836548,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨15518868191900218,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t28601 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done) .done)
def c28750 : Cut := ⟨28750,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f28750 : AnnotatedLeaf := [⟨⟨4528550717699082,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3997768355650994,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8590498394394876,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20081449477443968,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11481721514068379,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23377605578670633,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t28750 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done))
def c28767 : Cut := ⟨28767,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f28767 : AnnotatedLeaf := [⟨⟨14602737194795645,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9508433761874697,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2977162759186411,[0, 6, 2, 1, 11, 3, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15460282372507584,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15414083510735096,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14094894438828500,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t28767 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))
def c29058 : Cut := ⟨29058,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29058 : AnnotatedLeaf := [⟨⟨3833928558126528,[0, 5, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22236397707870603,[11, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨3932710368238085,[0, 5, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28470247958217121,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3720389496871192,[0, 5, 1, 4, 10]⟩,.terminal⟩,⟨⟨9863919948604403,[0, 5, 1, 3, 4]⟩,.terminal⟩]
def t29058 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done))
def cuts : List Cut := [c28088,c28147,c28354,c28592,c28601,c28750,c28767,c29058]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28088,t28088,c28088.box),(f28147,t28147,c28147.box),(f28354,t28354,c28354.box),(f28592,t28592,c28592.box),(f28601,t28601,c28601.box),(f28750,t28750,c28750.box),(f28767,t28767,c28767.box),(f29058,t29058,c29058.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28088 : FifthStrict.CornerKernel.rawCheck f28088 t28088 c28088.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28088 : StrictCut c28088 := physical c28088 f28088 t28088 check28088
theorem check28147 : FifthStrict.CornerKernel.rawCheck f28147 t28147 c28147.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28147 : StrictCut c28147 := physical c28147 f28147 t28147 check28147
theorem check28354 : FifthStrict.CornerKernel.rawCheck f28354 t28354 c28354.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28354 : StrictCut c28354 := physical c28354 f28354 t28354 check28354
theorem check28592 : FifthStrict.CornerKernel.rawCheck f28592 t28592 c28592.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28592 : StrictCut c28592 := physical c28592 f28592 t28592 check28592
theorem check28601 : FifthStrict.CornerKernel.rawCheck f28601 t28601 c28601.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28601 : StrictCut c28601 := physical c28601 f28601 t28601 check28601
theorem check28750 : FifthStrict.CornerKernel.rawCheck f28750 t28750 c28750.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28750 : StrictCut c28750 := physical c28750 f28750 t28750 check28750
theorem check28767 : FifthStrict.CornerKernel.rawCheck f28767 t28767 c28767.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28767 : StrictCut c28767 := physical c28767 f28767 t28767 check28767
theorem check29058 : FifthStrict.CornerKernel.rawCheck f29058 t29058 c29058.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29058 : StrictCut c29058 := physical c29058 f29058 t29058 check29058
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28088
  · exact area28147
  · exact area28354
  · exact area28592
  · exact area28601
  · exact area28750
  · exact area28767
  · exact area29058
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0778
