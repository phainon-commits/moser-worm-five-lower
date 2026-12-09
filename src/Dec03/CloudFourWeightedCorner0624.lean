import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0624
def c27356 : Cut := ⟨27356,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]⟩
def f27356 : AnnotatedLeaf := [⟨⟨6695212333524460,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3760749535513338,[0, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨6005376017956736,[0, 6, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23660091066060180,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14851740353750834,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17084424731122385,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t27356 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c27640 : Cut := ⟨27640,[(63668139768255964,64847179393594037),(88427971900355503,90196531338362613),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(6119317785085375,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f27640 : AnnotatedLeaf := [⟨⟨15498932753452553,[0, 9, 8, 5, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5751308069075436,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1751068638354331,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨21837503080235293,[5, 10, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27197576820382403,[0, 9, 2, 10, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21204676427917,[0, 2, 10, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t27640 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c27887 : Cut := ⟨27887,[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f27887 : AnnotatedLeaf := [⟨⟨4745988110370794,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11495213650020143,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7071210358657420,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1446418712975560,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45384077281792527,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1914685924111490,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27887 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c27888 : Cut := ⟨27888,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)]⟩
def f27888 : AnnotatedLeaf := [⟨⟨4745988110370794,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11495213650020143,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7071210358657420,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1446418712975560,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45384077281792527,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1914685924111490,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27888 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
def c28041 : Cut := ⟨28041,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]⟩
def f28041 : AnnotatedLeaf := [⟨⟨4500742615824486,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1745857433153508,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14348455946838631,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6107639572949235,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24234461259785284,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21120437209376789,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t28041 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)
def c28098 : Cut := ⟨28098,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f28098 : AnnotatedLeaf := [⟨⟨4572267848357661,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨7525037595775597,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨15623108452336610,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4838767311472197,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23000078068657807,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16498334761328060,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t28098 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c28142 : Cut := ⟨28142,[(66026219018932111,75458536021636699),(332489174345336692,336026293221350912),(0,7074237752028440),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28142 : AnnotatedLeaf := [⟨⟨6002328984529872,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨2497513831453979,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12164300127498894,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1912383325608694,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36870944568836367,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12610123200000128,[0, 2, 7, 1, 5]⟩,.terminal⟩]
def t28142 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)
def c28468 : Cut := ⟨28468,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f28468 : AnnotatedLeaf := [⟨⟨28988047632020584,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1885433569265726,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨11848933221720469,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8652866988813775,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3059651623732889,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17622661002374490,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28468 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c27356,c27640,c27887,c27888,c28041,c28098,c28142,c28468]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27356,t27356,c27356.box),(f27640,t27640,c27640.box),(f27887,t27887,c27887.box),(f27888,t27888,c27888.box),(f28041,t28041,c28041.box),(f28098,t28098,c28098.box),(f28142,t28142,c28142.box),(f28468,t28468,c28468.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27356 : FifthStrict.CornerKernel.rawCheck f27356 t27356 c27356.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27356 : StrictCut c27356 := physical c27356 f27356 t27356 check27356
theorem check27640 : FifthStrict.CornerKernel.rawCheck f27640 t27640 c27640.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27640 : StrictCut c27640 := physical c27640 f27640 t27640 check27640
theorem check27887 : FifthStrict.CornerKernel.rawCheck f27887 t27887 c27887.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27887 : StrictCut c27887 := physical c27887 f27887 t27887 check27887
theorem check27888 : FifthStrict.CornerKernel.rawCheck f27888 t27888 c27888.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27888 : StrictCut c27888 := physical c27888 f27888 t27888 check27888
theorem check28041 : FifthStrict.CornerKernel.rawCheck f28041 t28041 c28041.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28041 : StrictCut c28041 := physical c28041 f28041 t28041 check28041
theorem check28098 : FifthStrict.CornerKernel.rawCheck f28098 t28098 c28098.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28098 : StrictCut c28098 := physical c28098 f28098 t28098 check28098
theorem check28142 : FifthStrict.CornerKernel.rawCheck f28142 t28142 c28142.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28142 : StrictCut c28142 := physical c28142 f28142 t28142 check28142
theorem check28468 : FifthStrict.CornerKernel.rawCheck f28468 t28468 c28468.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28468 : StrictCut c28468 := physical c28468 f28468 t28468 check28468
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27356
  · exact area27640
  · exact area27887
  · exact area27888
  · exact area28041
  · exact area28098
  · exact area28142
  · exact area28468
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0624
