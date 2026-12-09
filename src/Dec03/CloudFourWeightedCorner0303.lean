import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0303
def c2632 : Cut := ⟨2632,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(2719696793371278,3399620991714097),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f2632 : AnnotatedLeaf := [⟨⟨17674036769886840,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12562300088046630,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2096507628082981,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨39724749551911484,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t2632 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c2656 : Cut := ⟨2656,[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(1359848396685639,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f2656 : AnnotatedLeaf := [⟨⟨29683007674180132,[0, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5542937178840921,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24893923857624304,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11937725327282577,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2656 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done .done) .done)
def c2704 : Cut := ⟨2704,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f2704 : AnnotatedLeaf := [⟨⟨18265833467871762,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11433498061604128,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11799268533836143,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30558993974615901,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t2704 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c2707 : Cut := ⟨2707,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8668670516222985),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f2707 : AnnotatedLeaf := [⟨⟨6012143661183402,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13480022507237136,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8151834108336621,[6, 2, 10, 1, 11, 5, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨44413593761170774,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t2707 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c2734 : Cut := ⟨2734,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f2734 : AnnotatedLeaf := [⟨⟨6685409323505952,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨40311369632340721,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21481868157123058,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3578946924958203,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2734 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c3205 : Cut := ⟨3205,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3205 : AnnotatedLeaf := [⟨⟨1047071709211298,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25269426572622270,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨36252348210476859,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9488747545617507,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t3205 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
def c3228 : Cut := ⟨3228,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f3228 : AnnotatedLeaf := [⟨⟨15365904907890221,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17361535649319362,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14824594282845373,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24505559197872979,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3228 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c3266 : Cut := ⟨3266,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f3266 : AnnotatedLeaf := [⟨⟨31919295681516131,[0, 9, 2, 3, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17481943491454654,[0, 9, 8, 10, 3, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21651826967067632,[0, 8, 5, 3, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1004527897889517,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t3266 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c2632,c2656,c2704,c2707,c2734,c3205,c3228,c3266]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2632,t2632,c2632.box),(f2656,t2656,c2656.box),(f2704,t2704,c2704.box),(f2707,t2707,c2707.box),(f2734,t2734,c2734.box),(f3205,t3205,c3205.box),(f3228,t3228,c3228.box),(f3266,t3266,c3266.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2632 : FifthStrict.CornerKernel.rawCheck f2632 t2632 c2632.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2632 : StrictCut c2632 := physical c2632 f2632 t2632 check2632
theorem check2656 : FifthStrict.CornerKernel.rawCheck f2656 t2656 c2656.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2656 : StrictCut c2656 := physical c2656 f2656 t2656 check2656
theorem check2704 : FifthStrict.CornerKernel.rawCheck f2704 t2704 c2704.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2704 : StrictCut c2704 := physical c2704 f2704 t2704 check2704
theorem check2707 : FifthStrict.CornerKernel.rawCheck f2707 t2707 c2707.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2707 : StrictCut c2707 := physical c2707 f2707 t2707 check2707
theorem check2734 : FifthStrict.CornerKernel.rawCheck f2734 t2734 c2734.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2734 : StrictCut c2734 := physical c2734 f2734 t2734 check2734
theorem check3205 : FifthStrict.CornerKernel.rawCheck f3205 t3205 c3205.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3205 : StrictCut c3205 := physical c3205 f3205 t3205 check3205
theorem check3228 : FifthStrict.CornerKernel.rawCheck f3228 t3228 c3228.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3228 : StrictCut c3228 := physical c3228 f3228 t3228 check3228
theorem check3266 : FifthStrict.CornerKernel.rawCheck f3266 t3266 c3266.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3266 : StrictCut c3266 := physical c3266 f3266 t3266 check3266
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2632
  · exact area2656
  · exact area2704
  · exact area2707
  · exact area2734
  · exact area3205
  · exact area3228
  · exact area3266
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0303
