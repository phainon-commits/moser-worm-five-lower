import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0578
def c18313 : Cut := ⟨18313,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-339962099171410,0),(-3229080932824647,-2690900777353873),(-4079545190056918,-3399620991714099),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-538180155470775,0)]⟩
def f18313 : AnnotatedLeaf := [⟨⟨12957347272505879,[0, 2, 7, 1, 11, 8, 4, 12]⟩,.terminal⟩,⟨⟨7396318233241885,[2, 7, 1, 11, 4, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨1551241400872110,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨15909326187829248,[0, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨34243360943478811,[2, 7, 1, 11, 3, 8, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t18313 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)
def c18359 : Cut := ⟨18359,[(0,4716158501352293),(313035020527258482,314803579965265592),(0,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(0,5922466976596886)]⟩
def f18359 : AnnotatedLeaf := [⟨⟨4223531791356212,[2, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12881499016675992,[2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23621038996965670,[9, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19596093755437532,[5, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11735430477492528,[2, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t18359 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (0,3) .done .done)))
def c18396 : Cut := ⟨18396,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f18396 : AnnotatedLeaf := [⟨⟨29691169854029590,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2836786708745615,[4, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨670420684394743,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23318987613989513,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15540229176768472,[9, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t18396 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)
def c18418 : Cut := ⟨18418,[(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(0,14148475504056880),(-16318180760227671,-13598483966856393),(11301783264886259,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18418 : AnnotatedLeaf := [⟨⟨3958862302899864,[4, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨2894190742517584,[4, 0, 7, 1, 11]⟩,.terminal⟩,⟨⟨35103069721651788,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16688984743633610,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13412486527225088,[0, 7, 1, 4, 12]⟩,.terminal⟩]
def t18418 : CornerProof.Search := (.branch (1,3) (.branch (0,3) (.branch (1,1) .done .done) .done) .done)
def c18525 : Cut := ⟨18525,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f18525 : AnnotatedLeaf := [⟨⟨13261108149842991,[0, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3856750855483003,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13342445897301876,[0, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24638356540331639,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16958932594968425,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t18525 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))
def c18737 : Cut := ⟨18737,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,10611356628042660),(-10878787173485114,-10198862975142295),(-7738811940871829,-4305441243766195),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f18737 : AnnotatedLeaf := [⟨⟨13883554617509540,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2292881505370933,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5343676746393403,[0, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37961616310587382,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12575864858066676,[2, 1, 4, 0, 6]⟩,.terminal⟩]
def t18737 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)
def c18738 : Cut := ⟨18738,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-6458161865649292,-4305441243766195),(-11728692421413639,-11558711371827934),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f18738 : AnnotatedLeaf := [⟨⟨17211214463472145,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨19600429480471224,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2791887408519687,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨14860474598848094,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17593588086616784,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t18738 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c18750 : Cut := ⟨18750,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f18750 : AnnotatedLeaf := [⟨⟨4975351688337555,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4380645953223728,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨10316760854304179,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27018575380498649,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25366260161563823,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t18750 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c18313,c18359,c18396,c18418,c18525,c18737,c18738,c18750]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18313,t18313,c18313.box),(f18359,t18359,c18359.box),(f18396,t18396,c18396.box),(f18418,t18418,c18418.box),(f18525,t18525,c18525.box),(f18737,t18737,c18737.box),(f18738,t18738,c18738.box),(f18750,t18750,c18750.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18313 : FifthStrict.CornerKernel.rawCheck f18313 t18313 c18313.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18313 : StrictCut c18313 := physical c18313 f18313 t18313 check18313
theorem check18359 : FifthStrict.CornerKernel.rawCheck f18359 t18359 c18359.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18359 : StrictCut c18359 := physical c18359 f18359 t18359 check18359
theorem check18396 : FifthStrict.CornerKernel.rawCheck f18396 t18396 c18396.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18396 : StrictCut c18396 := physical c18396 f18396 t18396 check18396
theorem check18418 : FifthStrict.CornerKernel.rawCheck f18418 t18418 c18418.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18418 : StrictCut c18418 := physical c18418 f18418 t18418 check18418
theorem check18525 : FifthStrict.CornerKernel.rawCheck f18525 t18525 c18525.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18525 : StrictCut c18525 := physical c18525 f18525 t18525 check18525
theorem check18737 : FifthStrict.CornerKernel.rawCheck f18737 t18737 c18737.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18737 : StrictCut c18737 := physical c18737 f18737 t18737 check18737
theorem check18738 : FifthStrict.CornerKernel.rawCheck f18738 t18738 c18738.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18738 : StrictCut c18738 := physical c18738 f18738 t18738 check18738
theorem check18750 : FifthStrict.CornerKernel.rawCheck f18750 t18750 c18750.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18750 : StrictCut c18750 := physical c18750 f18750 t18750 check18750
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18313
  · exact area18359
  · exact area18396
  · exact area18418
  · exact area18525
  · exact area18737
  · exact area18738
  · exact area18750
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0578
