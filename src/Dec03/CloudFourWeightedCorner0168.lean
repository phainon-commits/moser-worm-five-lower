import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0168
def c26313 : Cut := ⟨26313,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-16318180760227671,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26313 : AnnotatedLeaf := [⟨⟨4128724173728630,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 6 true (.side 11 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨9202483405034308,[4, 7, 12, 2, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10467695428964596,[4, 7, 12, 0, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8987239949710832,[4, 7, 9, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39271451080489567,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t26313 : CornerProof.Search := (.branch (1,3) .done .done)
def c26359 : Cut := ⟨26359,[(0,1179039625338073),(116724922908469264,120262041784483484),(0,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26359 : AnnotatedLeaf := [⟨⟨3358709521438637,[4, 0, 10, 1, 6]⟩,.terminal⟩,⟨⟨22836526088002687,[4, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨32014279047710556,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1266709309943511,[4, 0, 2, 5, 10, 1, 6]⟩,.terminal⟩,⟨⟨12581370070832543,[4, 7, 9, 1, 6]⟩,.terminal⟩]
def t26359 : CornerProof.Search := (.branch (1,3) .done .done)
def c26403 : Cut := ⟨26403,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-10878787173485114,-2719696793371279),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f26403 : AnnotatedLeaf := [⟨⟨29635436763805767,[2, 3, 1, 11, 4, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨12164133890629449,[8, 5, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2709025351924637,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8688161014546334,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18860837017021747,[4, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t26403 : CornerProof.Search := (.branch (0,1) .done .done)
def c26636 : Cut := ⟨26636,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f26636 : AnnotatedLeaf := [⟨⟨4405042272259325,[2, 10, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨6228104227454640,[2, 7, 10, 1, 5, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨3014263406925263,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨26825309464531431,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨31584874666757274,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t26636 : CornerProof.Search := (.branch (2,0) .done .done)
def c26665 : Cut := ⟨26665,[(61310060517579817,62489100142917890),(332489174345336692,339563412097365133),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1614540466412324),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26665 : AnnotatedLeaf := [⟨⟨25674766824101867,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4758262189512421,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7523281047805734,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8137884983109977,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25963398993397934,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t26665 : CornerProof.Search := (.branch (2,1) .done .done)
def c26720 : Cut := ⟨26720,[(14148475504056880,16506554754733027),(318340698841279812,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-13598483966856393),(6458161865649291,7534522176590839),(-20982367221095152,-10878787173485114),(8610882487532388,12839662377577572),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]⟩
def f26720 : AnnotatedLeaf := [⟨⟨6684350725391941,[4, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14444064268451163,[5, 12, 9, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4612039388868549,[5, 0, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14451499747464749,[9, 7, 1, 4, 6]⟩,.terminal⟩,⟨⟨31865639907751531,[5, 0, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t26720 : CornerProof.Search := (.branch (1,0) .done .done)
def c26737 : Cut := ⟨26737,[(56593902016227524,61310060517579817),(297117985585194491,311266461089251372),(0,14148475504056880),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f26737 : AnnotatedLeaf := [⟨⟨15571966959634444,[0, 6, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1172633004743743,[9, 7, 1, 4]⟩,.terminal⟩,⟨⟨634315434902821,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨39793086203643973,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨14885592435002953,[0, 6, 7, 1, 4]⟩,.terminal⟩]
def t26737 : CornerProof.Search := (.branch (1,0) .done .done)
def c26749 : Cut := ⟨26749,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f26749 : AnnotatedLeaf := [⟨⟨13041795386011411,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20460963947013852,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3008767721357442,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23540777645846523,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12005289337698706,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t26749 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c26313,c26359,c26403,c26636,c26665,c26720,c26737,c26749]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26313,t26313,c26313.box),(f26359,t26359,c26359.box),(f26403,t26403,c26403.box),(f26636,t26636,c26636.box),(f26665,t26665,c26665.box),(f26720,t26720,c26720.box),(f26737,t26737,c26737.box),(f26749,t26749,c26749.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26313 : FifthStrict.CornerKernel.rawCheck f26313 t26313 c26313.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26313 : StrictCut c26313 := physical c26313 f26313 t26313 check26313
theorem check26359 : FifthStrict.CornerKernel.rawCheck f26359 t26359 c26359.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26359 : StrictCut c26359 := physical c26359 f26359 t26359 check26359
theorem check26403 : FifthStrict.CornerKernel.rawCheck f26403 t26403 c26403.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26403 : StrictCut c26403 := physical c26403 f26403 t26403 check26403
theorem check26636 : FifthStrict.CornerKernel.rawCheck f26636 t26636 c26636.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26636 : StrictCut c26636 := physical c26636 f26636 t26636 check26636
theorem check26665 : FifthStrict.CornerKernel.rawCheck f26665 t26665 c26665.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26665 : StrictCut c26665 := physical c26665 f26665 t26665 check26665
theorem check26720 : FifthStrict.CornerKernel.rawCheck f26720 t26720 c26720.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26720 : StrictCut c26720 := physical c26720 f26720 t26720 check26720
theorem check26737 : FifthStrict.CornerKernel.rawCheck f26737 t26737 c26737.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26737 : StrictCut c26737 := physical c26737 f26737 t26737 check26737
theorem check26749 : FifthStrict.CornerKernel.rawCheck f26749 t26749 c26749.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26749 : StrictCut c26749 := physical c26749 f26749 t26749 check26749
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26313
  · exact area26359
  · exact area26403
  · exact area26636
  · exact area26665
  · exact area26720
  · exact area26737
  · exact area26749
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0168
