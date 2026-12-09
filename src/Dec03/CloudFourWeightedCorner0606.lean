import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0606
def c7958 : Cut := ⟨7958,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7958 : AnnotatedLeaf := [⟨⟨6892601993127751,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9793163200518479,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10322388830306528,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4044705879726828,[4, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1456087472991494,[4, 6, 2, 7, 10, 1, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨39548646661256852,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t7958 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (0,3) .done .done) .done))
def c8645 : Cut := ⟨8645,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f8645 : AnnotatedLeaf := [⟨⟨32951670275755376,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3742006558909789,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨351830354204625,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨752898959452060,[0, 9, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22892004215622278,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11367183673983805,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t8645 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)
def c9036 : Cut := ⟨9036,[(71921417145622478,72510936958291515),(344648020481635574,344869090411386463),(1768559438007110,3537118876014220),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9036 : AnnotatedLeaf := [⟨⟨2380069106866668,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3188962005841862,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22931039782798702,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16097435795754427,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16273738390687387,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11186348955978887,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t9036 : CornerProof.Search := (.branch (0,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)
def c9341 : Cut := ⟨9341,[(66026219018932111,75458536021636699),(345753370130390018,346637649849393573),(5305678314021330,6189958033024885),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1614540466412324)]⟩
def f9341 : AnnotatedLeaf := [⟨⟨3539890916356112,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3872212901954067,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24706750366000708,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6912240000238697,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22644159310682657,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10382340542695691,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t9341 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c9560 : Cut := ⟨9560,[(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f9560 : AnnotatedLeaf := [⟨⟨10236277267328743,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6291428296916659,[0, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨21484679102381799,[0, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12589176549227284,[0, 8, 2, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8246104312181764,[0, 8, 2, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13209928509891684,[2, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t9560 : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)
def c9864 : Cut := ⟨9864,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9864 : AnnotatedLeaf := [⟨⟨10824341824524341,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨34333694433034984,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3580254842347586,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12438621154215870,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10384837770674670,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨495844013130482,[0, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9864 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)
def c9874 : Cut := ⟨9874,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9874 : AnnotatedLeaf := [⟨⟨7411627077856398,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16577922213249842,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨28416757055730219,[0, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16217422682324606,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨3054962184515533,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨378902824251336,[2, 7, 10, 1, 3, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t9874 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done)
def c10197 : Cut := ⟨10197,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-2421810699618486,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f10197 : AnnotatedLeaf := [⟨⟨272928729884975,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨9623752924424712,[0, 6, 2, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14980323440522480,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4624242126246090,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6785744695344966,[2, 10, 1, 11, 3, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨35770602121504709,[0, 9, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t10197 : CornerProof.Search := (.branch (0,0) (.branch (0,1) (.branch (2,0) .done .done) .done) .done)
def cuts : List Cut := [c7958,c8645,c9036,c9341,c9560,c9864,c9874,c10197]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7958,t7958,c7958.box),(f8645,t8645,c8645.box),(f9036,t9036,c9036.box),(f9341,t9341,c9341.box),(f9560,t9560,c9560.box),(f9864,t9864,c9864.box),(f9874,t9874,c9874.box),(f10197,t10197,c10197.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7958 : FifthStrict.CornerKernel.rawCheck f7958 t7958 c7958.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7958 : StrictCut c7958 := physical c7958 f7958 t7958 check7958
theorem check8645 : FifthStrict.CornerKernel.rawCheck f8645 t8645 c8645.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8645 : StrictCut c8645 := physical c8645 f8645 t8645 check8645
theorem check9036 : FifthStrict.CornerKernel.rawCheck f9036 t9036 c9036.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9036 : StrictCut c9036 := physical c9036 f9036 t9036 check9036
theorem check9341 : FifthStrict.CornerKernel.rawCheck f9341 t9341 c9341.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9341 : StrictCut c9341 := physical c9341 f9341 t9341 check9341
theorem check9560 : FifthStrict.CornerKernel.rawCheck f9560 t9560 c9560.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9560 : StrictCut c9560 := physical c9560 f9560 t9560 check9560
theorem check9864 : FifthStrict.CornerKernel.rawCheck f9864 t9864 c9864.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9864 : StrictCut c9864 := physical c9864 f9864 t9864 check9864
theorem check9874 : FifthStrict.CornerKernel.rawCheck f9874 t9874 c9874.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9874 : StrictCut c9874 := physical c9874 f9874 t9874 check9874
theorem check10197 : FifthStrict.CornerKernel.rawCheck f10197 t10197 c10197.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10197 : StrictCut c10197 := physical c10197 f10197 t10197 check10197
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7958
  · exact area8645
  · exact area9036
  · exact area9341
  · exact area9560
  · exact area9864
  · exact area9874
  · exact area10197
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0606
