import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0753
def c28731 : Cut := ⟨28731,[(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28731 : AnnotatedLeaf := [⟨⟨33124053153569153,[0, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11100591472745743,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨427547537270958,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16017427278635324,[0, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11387974595706757,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t28731 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)
def c28788 : Cut := ⟨28788,[(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28788 : AnnotatedLeaf := [⟨⟨26619465057864918,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3637797511292686,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6131234609812938,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12123509752542394,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 1 6 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨23545587106414998,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t28788 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c28848 : Cut := ⟨28848,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,10611356628042660),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28848 : AnnotatedLeaf := [⟨⟨10543834869531991,[0, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9720507754415982,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12549278560228036,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25343214990068989,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13900757863682937,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t28848 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done))
def c28940 : Cut := ⟨28940,[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28940 : AnnotatedLeaf := [⟨⟨23128353124066681,[0, 2, 10, 1, 11, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2514807149619923,[2, 1, 11, 7, 8, 0]⟩,.terminal⟩,⟨⟨10148889790683493,[0, 9, 2, 6, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11412626939779012,[2, 10, 1, 0, 9, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24852917033778824,[0, 9, 2, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28940 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)
def c29004 : Cut := ⟨29004,[(63668139768255964,64847179393594037),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-8341792409797002),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29004 : AnnotatedLeaf := [⟨⟨28195460214463561,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4370423646760726,[0, 9, 8, 2, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1325379106145641,[0, 9, 5, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20467396456376023,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17698934614181983,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29004 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (1,3) .done (.branch (2,0) .done .done))) .done)
def c29051 : Cut := ⟨29051,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29051 : AnnotatedLeaf := [⟨⟨27298477700219427,[2, 12, 1, 7, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5629657196228874,[11, 5, 1, 4]⟩,.terminal⟩,⟨⟨4887150022700993,[0, 5, 1, 3, 4, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨14737660917746068,[0, 8, 5, 1, 7, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨19504648201032571,[0, 5, 1, 3, 7, 10]⟩,(.rotate 1 .terminal)⟩]
def t29051 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,3) (.branch (1,1) .done .done) .done) .done))
def c29099 : Cut := ⟨29099,[(66026219018932111,68384298269608258),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(7139204082599604,7479166181771014),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f29099 : AnnotatedLeaf := [⟨⟨15468426234267874,[2, 10, 3, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3328261869949578,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨27455671629843543,[0, 9, 8, 5, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18985698776258639,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6819535527608300,[0, 9, 2, 10, 3, 7]⟩,(.rotate 5 .terminal)⟩]
def t29099 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))
def c29102 : Cut := ⟨29102,[(66026219018932111,70742377520284405),(99039328528398163,102576447404412383),(0,7074237752028440),(19037877553598947,21757574346970226),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-12871337454764764,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,0)]⟩
def f29102 : AnnotatedLeaf := [⟨⟨29258012633062780,[0, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13252198732743360,[0, 8, 5, 10, 3, 7]⟩,.terminal⟩,⟨⟨3227523191756733,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18434884546652413,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨7884974933712648,[0, 8, 5, 10, 11, 7]⟩,.terminal⟩]
def t29102 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (2,3) .done .done) .done) .done))
def cuts : List Cut := [c28731,c28788,c28848,c28940,c29004,c29051,c29099,c29102]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28731,t28731,c28731.box),(f28788,t28788,c28788.box),(f28848,t28848,c28848.box),(f28940,t28940,c28940.box),(f29004,t29004,c29004.box),(f29051,t29051,c29051.box),(f29099,t29099,c29099.box),(f29102,t29102,c29102.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28731 : FifthStrict.CornerKernel.rawCheck f28731 t28731 c28731.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28731 : StrictCut c28731 := physical c28731 f28731 t28731 check28731
theorem check28788 : FifthStrict.CornerKernel.rawCheck f28788 t28788 c28788.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28788 : StrictCut c28788 := physical c28788 f28788 t28788 check28788
theorem check28848 : FifthStrict.CornerKernel.rawCheck f28848 t28848 c28848.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28848 : StrictCut c28848 := physical c28848 f28848 t28848 check28848
theorem check28940 : FifthStrict.CornerKernel.rawCheck f28940 t28940 c28940.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28940 : StrictCut c28940 := physical c28940 f28940 t28940 check28940
theorem check29004 : FifthStrict.CornerKernel.rawCheck f29004 t29004 c29004.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29004 : StrictCut c29004 := physical c29004 f29004 t29004 check29004
theorem check29051 : FifthStrict.CornerKernel.rawCheck f29051 t29051 c29051.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29051 : StrictCut c29051 := physical c29051 f29051 t29051 check29051
theorem check29099 : FifthStrict.CornerKernel.rawCheck f29099 t29099 c29099.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29099 : StrictCut c29099 := physical c29099 f29099 t29099 check29099
theorem check29102 : FifthStrict.CornerKernel.rawCheck f29102 t29102 c29102.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29102 : StrictCut c29102 := physical c29102 f29102 t29102 check29102
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28731
  · exact area28788
  · exact area28848
  · exact area28940
  · exact area29004
  · exact area29051
  · exact area29099
  · exact area29102
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0753
