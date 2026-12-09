import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0218
def c13439 : Cut := ⟨13439,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-9518938776799475,-5439393586742557),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f13439 : AnnotatedLeaf := [⟨⟨5957412675919864,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2487641220494842,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6648437220523437,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15389385034388572,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7384389891182440,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21258249303529365,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12932078691889411,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13439 : CornerProof.Search := (.branch (1,3) .done .done)
def c13499 : Cut := ⟨13499,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f13499 : AnnotatedLeaf := [⟨⟨6527734769729603,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12796662873026566,[0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3631786686608622,[0, 9, 6, 2, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6074482126937495,[0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28677363533105901,[4, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11151463917963738,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3198100130556008,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t13499 : CornerProof.Search := (.branch (0,0) .done .done)
def c15994 : Cut := ⟨15994,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15994 : AnnotatedLeaf := [⟨⟨164429592929434,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12241921360430084,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5493257791207412,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12078022543738333,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12094385886595624,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11747283303193421,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18238293559833624,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15994 : CornerProof.Search := (.branch (2,1) .done .done)
def c16193 : Cut := ⟨16193,[(0,9432317002704587),(433297062311741966,435065621749749076),(0,10611356628042660),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f16193 : AnnotatedLeaf := [⟨⟨7487140705631200,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7916046528549773,[0, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1484776412880248,[0, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30768572982472056,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2199792389303561,[0, 6, 1, 7, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12216883147941755,[8, 9, 6, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9984381871149339,[8, 9, 6, 1, 11]⟩,.terminal⟩]
def t16193 : CornerProof.Search := (.branch (2,3) .done .done)
def c16204 : Cut := ⟨16204,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16204 : AnnotatedLeaf := [⟨⟨17497144960183734,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1732316442139494,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6818954238997196,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16115334093382478,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16962853320717623,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7013264675022278,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5917726307485129,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16204 : CornerProof.Search := (.branch (1,0) .done .done)
def c16564 : Cut := ⟨16564,[(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-5099431487571148,-4759469388399738),(-1883630544147711,-1614540466412324),(-8159090380113836,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]⟩
def f16564 : AnnotatedLeaf := [⟨⟨7733842128611033,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨680527770764879,[4, 0, 2, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨2680660168261983,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6142477546169128,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11636130140934275,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21288970194056307,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨21894986089130327,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16564 : CornerProof.Search := (.branch (0,3) .done .done)
def c17183 : Cut := ⟨17183,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17183 : AnnotatedLeaf := [⟨⟨7514152158302968,[4, 0, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨21397761711466384,[4, 0, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3472761924580714,[8, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10547203655205265,[4, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨12101123367898011,[4, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨59769396473396,[0, 8, 5, 10, 1, 12]⟩,.terminal⟩,⟨⟨16964821824001194,[4, 0, 7, 2, 1, 6]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t17183 : CornerProof.Search := (.branch (1,0) .done .done)
def c18558 : Cut := ⟨18558,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,10878787173485113),(-8610882487532389,-6458161865649292),(0,4079545190056917),(-4305441243766195,0)]⟩
def f18558 : AnnotatedLeaf := [⟨⟨2112297968952482,[0, 9, 2, 7, 3, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9121653015095045,[0, 2, 7, 3, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12770620177677348,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24315878991173551,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2556684501258975,[0, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11229028801856390,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9951430581914141,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t18558 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c13439,c13499,c15994,c16193,c16204,c16564,c17183,c18558]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13439,t13439,c13439.box),(f13499,t13499,c13499.box),(f15994,t15994,c15994.box),(f16193,t16193,c16193.box),(f16204,t16204,c16204.box),(f16564,t16564,c16564.box),(f17183,t17183,c17183.box),(f18558,t18558,c18558.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13439 : FifthStrict.CornerKernel.rawCheck f13439 t13439 c13439.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13439 : StrictCut c13439 := physical c13439 f13439 t13439 check13439
theorem check13499 : FifthStrict.CornerKernel.rawCheck f13499 t13499 c13499.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13499 : StrictCut c13499 := physical c13499 f13499 t13499 check13499
theorem check15994 : FifthStrict.CornerKernel.rawCheck f15994 t15994 c15994.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15994 : StrictCut c15994 := physical c15994 f15994 t15994 check15994
theorem check16193 : FifthStrict.CornerKernel.rawCheck f16193 t16193 c16193.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16193 : StrictCut c16193 := physical c16193 f16193 t16193 check16193
theorem check16204 : FifthStrict.CornerKernel.rawCheck f16204 t16204 c16204.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16204 : StrictCut c16204 := physical c16204 f16204 t16204 check16204
theorem check16564 : FifthStrict.CornerKernel.rawCheck f16564 t16564 c16564.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16564 : StrictCut c16564 := physical c16564 f16564 t16564 check16564
theorem check17183 : FifthStrict.CornerKernel.rawCheck f17183 t17183 c17183.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17183 : StrictCut c17183 := physical c17183 f17183 t17183 check17183
theorem check18558 : FifthStrict.CornerKernel.rawCheck f18558 t18558 c18558.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18558 : StrictCut c18558 := physical c18558 f18558 t18558 check18558
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13439
  · exact area13499
  · exact area15994
  · exact area16193
  · exact area16204
  · exact area16564
  · exact area17183
  · exact area18558
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0218
