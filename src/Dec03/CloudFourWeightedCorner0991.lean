import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0991
def c20738 : Cut := ⟨20738,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-8072702332061615),(-9518938776799475,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f20738 : AnnotatedLeaf := [⟨⟨9812430339905904,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2872925756756383,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨52291402115044595,[0, 9, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7080835826221053,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t20738 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (0,1) (.branch (1,1) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) .done) .done) .done))
def c21038 : Cut := ⟨21038,[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-7336559069066381,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21038 : AnnotatedLeaf := [⟨⟨602052295056369,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28511983572568701,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23063667742474774,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19879890427828090,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t21038 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,0) (.branch (0,1) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done)))) .done) .done))
def c21404 : Cut := ⟨21404,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(12918559768513571,13598483966856391),(8610882487532388,10763603109415485),(0,4079545190056917),(0,4305441243766194)]⟩
def f21404 : AnnotatedLeaf := [⟨⟨42038347039107569,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4951972674009543,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14304704521293840,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10762569803516981,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t21404 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done)) .done))) .done)
def c21752 : Cut := ⟨21752,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21752 : AnnotatedLeaf := [⟨⟨4605693348619223,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3205960965547200,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14895987953036430,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨49349951770725081,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t21752 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,0) (.branch (0,3) .done .done) .done) .done)))) .done)
def c25977 : Cut := ⟨25977,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-12916323731298583,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-4688886362951802),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f25977 : AnnotatedLeaf := [⟨⟨2065985182104034,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18491769459025163,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15046769750550717,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨36453069646248020,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25977 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (1,2) (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (1,1) .done .done) .done) .done)) .done) .done) .done)
def c26810 : Cut := ⟨26810,[(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(0,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f26810 : AnnotatedLeaf := [⟨⟨21986552534191531,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9377408105100365,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16861368901622711,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23832264497013327,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t26810 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))))) .done))
def c27116 : Cut := ⟨27116,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f27116 : AnnotatedLeaf := [⟨⟨5883752160702563,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨37207427448144449,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3096120980881801,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25870293448199122,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27116 : CornerProof.Search := (.branch (0,3) (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (0,0) .done .done) (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)) .done)
def c27279 : Cut := ⟨27279,[(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,14148475504056880),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27279 : AnnotatedLeaf := [⟨⟨37811380694589133,[0, 2, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1165632752425513,[8, 0, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15256126043430471,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17824454547482817,[8, 9, 6, 1, 11]⟩,.terminal⟩]
def t27279 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (2,3) (.branch (2,2) (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done) .done) .done) .done)
def cuts : List Cut := [c20738,c21038,c21404,c21752,c25977,c26810,c27116,c27279]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20738,t20738,c20738.box),(f21038,t21038,c21038.box),(f21404,t21404,c21404.box),(f21752,t21752,c21752.box),(f25977,t25977,c25977.box),(f26810,t26810,c26810.box),(f27116,t27116,c27116.box),(f27279,t27279,c27279.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20738 : FifthStrict.CornerKernel.rawCheck f20738 t20738 c20738.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20738 : StrictCut c20738 := physical c20738 f20738 t20738 check20738
theorem check21038 : FifthStrict.CornerKernel.rawCheck f21038 t21038 c21038.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21038 : StrictCut c21038 := physical c21038 f21038 t21038 check21038
theorem check21404 : FifthStrict.CornerKernel.rawCheck f21404 t21404 c21404.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21404 : StrictCut c21404 := physical c21404 f21404 t21404 check21404
theorem check21752 : FifthStrict.CornerKernel.rawCheck f21752 t21752 c21752.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21752 : StrictCut c21752 := physical c21752 f21752 t21752 check21752
theorem check25977 : FifthStrict.CornerKernel.rawCheck f25977 t25977 c25977.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25977 : StrictCut c25977 := physical c25977 f25977 t25977 check25977
theorem check26810 : FifthStrict.CornerKernel.rawCheck f26810 t26810 c26810.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26810 : StrictCut c26810 := physical c26810 f26810 t26810 check26810
theorem check27116 : FifthStrict.CornerKernel.rawCheck f27116 t27116 c27116.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27116 : StrictCut c27116 := physical c27116 f27116 t27116 check27116
theorem check27279 : FifthStrict.CornerKernel.rawCheck f27279 t27279 c27279.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27279 : StrictCut c27279 := physical c27279 f27279 t27279 check27279
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20738
  · exact area21038
  · exact area21404
  · exact area21752
  · exact area25977
  · exact area26810
  · exact area27116
  · exact area27279
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0991
