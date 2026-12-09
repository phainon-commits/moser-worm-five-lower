import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0602
def c2660 : Cut := ⟨2660,[(62489100142917890,63668139768255964),(333373454064340247,334257733783343802),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2660 : AnnotatedLeaf := [⟨⟨4922821635149133,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2842027820689991,[0, 9, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3839619094282511,[0, 2, 7, 10, 1, 3, 4, 5]⟩,.terminal⟩,⟨⟨27441632171835607,[2, 7, 1, 4, 5, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16964293048410793,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨16047200267559897,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2660 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c2717 : Cut := ⟨2717,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-10225422953944712),(-5439393586742557,-1359848396685640),(-3654868535418822,-971559025596845)]⟩
def f2717 : AnnotatedLeaf := [⟨⟨14441396840435067,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨12755070869459904,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11124079077867970,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7543663042682521,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10882616314032288,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15310767893450184,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2717 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (1,1) .done .done)))
def c2750 : Cut := ⟨2750,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f2750 : AnnotatedLeaf := [⟨⟨3359322151744438,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨7387283724159003,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨11153643732240979,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5313166912559398,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24195550735465555,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20648626781758559,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t2750 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c2752 : Cut := ⟨2752,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(1768559438007110,7074237752028440),(-12918559768513574,-12578597669342164),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f2752 : AnnotatedLeaf := [⟨⟨10304285955393957,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨4571617456513875,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15442803130288739,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16254871534566698,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18394895392207530,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7089120568957134,[2, 7, 10, 1, 11, 8, 5, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t2752 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (2,3) .done .done) .done))
def c2848 : Cut := ⟨2848,[(11790396253380733,14148475504056880),(431528502873734856,452751216129820178),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-19037877553598949,-10878787173485114),(10763603109415485,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f2848 : AnnotatedLeaf := [⟨⟨2583159395474073,[4, 0, 2, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6717694865912139,[8, 9, 1, 11, 7]⟩,.terminal⟩,⟨⟨999843575811927,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28547763742340470,[0, 2, 6, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33090555706738185,[9, 2, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨118576751651138,[8, 9, 10, 1, 11]⟩,.terminal⟩]
def t2848 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)
def c3093 : Cut := ⟨3093,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3886116453789807,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3093 : AnnotatedLeaf := [⟨⟨23003009659813646,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21853943308545422,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4310327685390688,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9637083939609699,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1277357259347786,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11975872185220692,[0, 9, 6, 2, 1, 11, 3, 8, 5, 4]⟩,(.rotate 3 .terminal)⟩]
def t3093 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c3729 : Cut := ⟨3729,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3729 : AnnotatedLeaf := [⟨⟨16137182764665495,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5142328954704123,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7560602493564747,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9971852650785065,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8483904981703259,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24761722192505243,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t3729 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done))
def c3904 : Cut := ⟨3904,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3904 : AnnotatedLeaf := [⟨⟨10272875906037636,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3001547118089277,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6876632668087261,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11409092514791452,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6329201038117957,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨34168244792804349,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t3904 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c2660,c2717,c2750,c2752,c2848,c3093,c3729,c3904]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2660,t2660,c2660.box),(f2717,t2717,c2717.box),(f2750,t2750,c2750.box),(f2752,t2752,c2752.box),(f2848,t2848,c2848.box),(f3093,t3093,c3093.box),(f3729,t3729,c3729.box),(f3904,t3904,c3904.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2660 : FifthStrict.CornerKernel.rawCheck f2660 t2660 c2660.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2660 : StrictCut c2660 := physical c2660 f2660 t2660 check2660
theorem check2717 : FifthStrict.CornerKernel.rawCheck f2717 t2717 c2717.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2717 : StrictCut c2717 := physical c2717 f2717 t2717 check2717
theorem check2750 : FifthStrict.CornerKernel.rawCheck f2750 t2750 c2750.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2750 : StrictCut c2750 := physical c2750 f2750 t2750 check2750
theorem check2752 : FifthStrict.CornerKernel.rawCheck f2752 t2752 c2752.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2752 : StrictCut c2752 := physical c2752 f2752 t2752 check2752
theorem check2848 : FifthStrict.CornerKernel.rawCheck f2848 t2848 c2848.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2848 : StrictCut c2848 := physical c2848 f2848 t2848 check2848
theorem check3093 : FifthStrict.CornerKernel.rawCheck f3093 t3093 c3093.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3093 : StrictCut c3093 := physical c3093 f3093 t3093 check3093
theorem check3729 : FifthStrict.CornerKernel.rawCheck f3729 t3729 c3729.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3729 : StrictCut c3729 := physical c3729 f3729 t3729 check3729
theorem check3904 : FifthStrict.CornerKernel.rawCheck f3904 t3904 c3904.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3904 : StrictCut c3904 := physical c3904 f3904 t3904 check3904
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2660
  · exact area2717
  · exact area2750
  · exact area2752
  · exact area2848
  · exact area3093
  · exact area3729
  · exact area3904
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0602
