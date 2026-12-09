import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0781
def c2635 : Cut := ⟨2635,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2635 : AnnotatedLeaf := [⟨⟨15297388455562003,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2613377182462602,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4371999186054365,[0, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17227399302457790,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9113521027377489,[0, 6, 2, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7568254281915032,[0, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15865654602098652,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t2635 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done) .done)
def c2679 : Cut := ⟨2679,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f2679 : AnnotatedLeaf := [⟨⟨4187867313344837,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5578800598102767,[0, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9348947084866101,[0, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10572306111400763,[0, 2, 1, 9, 8, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15596830761576404,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨11169350186901670,[0, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15603491981735391,[0, 6, 2, 12, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2679 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done .done) (.branch (2,3) .done (.branch (2,1) .done .done)))
def c2749 : Cut := ⟨2749,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-14958332363542032,-14278408165199213),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f2749 : AnnotatedLeaf := [⟨⟨555090055178842,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14803923928301841,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18127629524522807,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9902147943393405,[6, 2, 10, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10823507037297412,[0, 9, 6, 2, 1, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨9466299155116495,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8378996394117129,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2749 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (1,1) .done .done) .done) .done))
def c3544 : Cut := ⟨3544,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3544 : AnnotatedLeaf := [⟨⟨44348779036197569,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨3665593875945802,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨9993978429465716,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨1991914877415424,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1224096897520968,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6746138166724425,[12, 0, 6, 2, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨4087092754658029,[2, 7, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t3544 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))
def c5449 : Cut := ⟨5449,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5449 : AnnotatedLeaf := [⟨⟨11707087991971996,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨116910131677212,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨671206976860885,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36651559747410748,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5497321046877617,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8518629671901420,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8894878471228055,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5449 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def c6070 : Cut := ⟨6070,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6070 : AnnotatedLeaf := [⟨⟨9028672426792,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨21140639729927467,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨340672884626872,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2035722221688910,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14359885952937595,[2, 7, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11342109732270943,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22829534844049353,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t6070 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (1,3) .done .done) .done) .done))
def c6196 : Cut := ⟨6196,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6196 : AnnotatedLeaf := [⟨⟨4678012362930308,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2568646996049347,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4571011087289035,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11426618783732302,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14280165077191277,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26540976395695187,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7992163335040476,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6196 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done))
def c6577 : Cut := ⟨6577,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6577 : AnnotatedLeaf := [⟨⟨13154261424479667,[4, 0, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1947608390276150,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨395907912024124,[9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10444492080606357,[4, 0, 9, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13035400045332363,[9, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10276945564556764,[9, 2, 10, 1, 4, 7, 12]⟩,(.cut 3 5 true (.side 4 true) .terminal (.cut 1 3 true (.side 9 true) .terminal .terminal))⟩,⟨⟨22802978620652508,[9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t6577 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (0,1) .done .done) (.branch (0,1) .done .done)) .done)
def cuts : List Cut := [c2635,c2679,c2749,c3544,c5449,c6070,c6196,c6577]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2635,t2635,c2635.box),(f2679,t2679,c2679.box),(f2749,t2749,c2749.box),(f3544,t3544,c3544.box),(f5449,t5449,c5449.box),(f6070,t6070,c6070.box),(f6196,t6196,c6196.box),(f6577,t6577,c6577.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2635 : FifthStrict.CornerKernel.rawCheck f2635 t2635 c2635.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2635 : StrictCut c2635 := physical c2635 f2635 t2635 check2635
theorem check2679 : FifthStrict.CornerKernel.rawCheck f2679 t2679 c2679.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2679 : StrictCut c2679 := physical c2679 f2679 t2679 check2679
theorem check2749 : FifthStrict.CornerKernel.rawCheck f2749 t2749 c2749.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2749 : StrictCut c2749 := physical c2749 f2749 t2749 check2749
theorem check3544 : FifthStrict.CornerKernel.rawCheck f3544 t3544 c3544.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3544 : StrictCut c3544 := physical c3544 f3544 t3544 check3544
theorem check5449 : FifthStrict.CornerKernel.rawCheck f5449 t5449 c5449.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5449 : StrictCut c5449 := physical c5449 f5449 t5449 check5449
theorem check6070 : FifthStrict.CornerKernel.rawCheck f6070 t6070 c6070.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6070 : StrictCut c6070 := physical c6070 f6070 t6070 check6070
theorem check6196 : FifthStrict.CornerKernel.rawCheck f6196 t6196 c6196.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6196 : StrictCut c6196 := physical c6196 f6196 t6196 check6196
theorem check6577 : FifthStrict.CornerKernel.rawCheck f6577 t6577 c6577.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6577 : StrictCut c6577 := physical c6577 f6577 t6577 check6577
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2635
  · exact area2679
  · exact area2749
  · exact area3544
  · exact area5449
  · exact area6070
  · exact area6196
  · exact area6577
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0781
