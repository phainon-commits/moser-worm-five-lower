import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0869
def c19268 : Cut := ⟨19268,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f19268 : AnnotatedLeaf := [⟨⟨15566464785863394,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21176719111413525,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5184750485335772,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28728215254465029,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1401444400850214,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19268 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,1) .done .done) .done))))
def c19349 : Cut := ⟨19349,[(0,9432317002704587),(314803579965265592,318340698841279812),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-9518938776799475),(12916323731298582,16457794510403977),(-5439393586742557,0),(0,8610882487532388)]⟩
def f19349 : AnnotatedLeaf := [⟨⟨10115097012865120,[4, 0, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17847822825229317,[0, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20942265080342817,[0, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11748437665849908,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11403971453640771,[4, 9, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19349 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done .done) (.branch (0,3) (.branch (1,0) (.branch (1,3) .done .done) .done) .done))
def c19400 : Cut := ⟨19400,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19400 : AnnotatedLeaf := [⟨⟨15990062614665886,[0, 9, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8904667855666077,[0, 9, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12543833960480124,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21567466237771841,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13051563369344004,[0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19400 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done))))
def c19412 : Cut := ⟨19412,[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,10611356628042660),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19412 : AnnotatedLeaf := [⟨⟨8357550252691591,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16958958031299120,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15693241892440943,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2641061782149568,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28406782079346711,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t19412 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (0,3) (.branch (1,1) .done (.branch (2,3) .done .done)) .done) .done) .done)
def c19691 : Cut := ⟨19691,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f19691 : AnnotatedLeaf := [⟨⟨15012213753743064,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14895063886450487,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21871782390928610,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13365689659525878,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6912844347279894,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19691 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (2,3) .done .done) .done) .done)) .done)
def c19787 : Cut := ⟨19787,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,10611356628042660),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f19787 : AnnotatedLeaf := [⟨⟨6711000080336364,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25912555325072516,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9811615008228549,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13995535447289341,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15626888177001164,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t19787 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done))) .done)
def c19821 : Cut := ⟨19821,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19821 : AnnotatedLeaf := [⟨⟨8764178966010180,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12545390548626531,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18091972040285921,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21473587370473814,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11182465112531487,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t19821 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)))
def c19825 : Cut := ⟨19825,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19825 : AnnotatedLeaf := [⟨⟨7295815190677360,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16791851083197464,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨283374847518434,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34786234172777915,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12900318743756760,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t19825 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done .done))) .done))
def cuts : List Cut := [c19268,c19349,c19400,c19412,c19691,c19787,c19821,c19825]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19268,t19268,c19268.box),(f19349,t19349,c19349.box),(f19400,t19400,c19400.box),(f19412,t19412,c19412.box),(f19691,t19691,c19691.box),(f19787,t19787,c19787.box),(f19821,t19821,c19821.box),(f19825,t19825,c19825.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19268 : FifthStrict.CornerKernel.rawCheck f19268 t19268 c19268.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19268 : StrictCut c19268 := physical c19268 f19268 t19268 check19268
theorem check19349 : FifthStrict.CornerKernel.rawCheck f19349 t19349 c19349.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19349 : StrictCut c19349 := physical c19349 f19349 t19349 check19349
theorem check19400 : FifthStrict.CornerKernel.rawCheck f19400 t19400 c19400.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19400 : StrictCut c19400 := physical c19400 f19400 t19400 check19400
theorem check19412 : FifthStrict.CornerKernel.rawCheck f19412 t19412 c19412.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19412 : StrictCut c19412 := physical c19412 f19412 t19412 check19412
theorem check19691 : FifthStrict.CornerKernel.rawCheck f19691 t19691 c19691.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19691 : StrictCut c19691 := physical c19691 f19691 t19691 check19691
theorem check19787 : FifthStrict.CornerKernel.rawCheck f19787 t19787 c19787.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19787 : StrictCut c19787 := physical c19787 f19787 t19787 check19787
theorem check19821 : FifthStrict.CornerKernel.rawCheck f19821 t19821 c19821.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19821 : StrictCut c19821 := physical c19821 f19821 t19821 check19821
theorem check19825 : FifthStrict.CornerKernel.rawCheck f19825 t19825 c19825.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19825 : StrictCut c19825 := physical c19825 f19825 t19825 check19825
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19268
  · exact area19349
  · exact area19400
  · exact area19412
  · exact area19691
  · exact area19787
  · exact area19821
  · exact area19825
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0869
