import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0412
def c9277 : Cut := ⟨9277,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f9277 : AnnotatedLeaf := [⟨⟨6057792140948638,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19892929878094670,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6884741086086826,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨5306693036831555,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15901213495645681,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18014224400320563,[2, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9277 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done .done) .done)
def c9521 : Cut := ⟨9521,[(58951981266903670,61310060517579817),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9521 : AnnotatedLeaf := [⟨⟨12737785490367089,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12718388450723810,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨449351156869869,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨32351433936477790,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3306919494766373,[0, 9, 8, 5, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10493715508723002,[0, 8, 5, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t9521 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
def c9583 : Cut := ⟨9583,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f9583 : AnnotatedLeaf := [⟨⟨11866439962613514,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1198680021177290,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9468740384876166,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11731207026059570,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12925316650224387,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24867209992977007,[0, 9, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t9583 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done .done) .done)
def c9775 : Cut := ⟨9775,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9775 : AnnotatedLeaf := [⟨⟨3962295847255771,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨4881991419543818,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨7773300362703044,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨39624693691479743,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12535470307597736,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨3279842409347822,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 4 .terminal)⟩]
def t9775 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c9923 : Cut := ⟨9923,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f9923 : AnnotatedLeaf := [⟨⟨6277105481021657,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17101644948701,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2623127509061528,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14664216488589069,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22732457654877960,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25743585259429017,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,.terminal⟩]
def t9923 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c10132 : Cut := ⟨10132,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10132 : AnnotatedLeaf := [⟨⟨1041591944315904,[2, 3, 1, 11, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1397230758182577,[2, 3, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨28187327694155519,[4, 0, 8, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨23836677304067797,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨785666789267171,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16809099547938966,[0, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t10132 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done .done) .done)
def c10181 : Cut := ⟨10181,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10181 : AnnotatedLeaf := [⟨⟨6450472671847098,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9507401239101294,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨992992773116209,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14555620088545793,[0, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18940242828326881,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21610864436990658,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10181 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done .done) .done)
def c10299 : Cut := ⟨10299,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f10299 : AnnotatedLeaf := [⟨⟨13515047253740776,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨8382378561408487,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1688749267862659,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8079926826439856,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13899857864333403,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26491634264142752,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10299 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c9277,c9521,c9583,c9775,c9923,c10132,c10181,c10299]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9277,t9277,c9277.box),(f9521,t9521,c9521.box),(f9583,t9583,c9583.box),(f9775,t9775,c9775.box),(f9923,t9923,c9923.box),(f10132,t10132,c10132.box),(f10181,t10181,c10181.box),(f10299,t10299,c10299.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9277 : FifthStrict.CornerKernel.rawCheck f9277 t9277 c9277.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9277 : StrictCut c9277 := physical c9277 f9277 t9277 check9277
theorem check9521 : FifthStrict.CornerKernel.rawCheck f9521 t9521 c9521.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9521 : StrictCut c9521 := physical c9521 f9521 t9521 check9521
theorem check9583 : FifthStrict.CornerKernel.rawCheck f9583 t9583 c9583.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9583 : StrictCut c9583 := physical c9583 f9583 t9583 check9583
theorem check9775 : FifthStrict.CornerKernel.rawCheck f9775 t9775 c9775.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9775 : StrictCut c9775 := physical c9775 f9775 t9775 check9775
theorem check9923 : FifthStrict.CornerKernel.rawCheck f9923 t9923 c9923.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9923 : StrictCut c9923 := physical c9923 f9923 t9923 check9923
theorem check10132 : FifthStrict.CornerKernel.rawCheck f10132 t10132 c10132.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10132 : StrictCut c10132 := physical c10132 f10132 t10132 check10132
theorem check10181 : FifthStrict.CornerKernel.rawCheck f10181 t10181 c10181.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10181 : StrictCut c10181 := physical c10181 f10181 t10181 check10181
theorem check10299 : FifthStrict.CornerKernel.rawCheck f10299 t10299 c10299.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10299 : StrictCut c10299 := physical c10299 f10299 t10299 check10299
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9277
  · exact area9521
  · exact area9583
  · exact area9775
  · exact area9923
  · exact area10132
  · exact area10181
  · exact area10299
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0412
