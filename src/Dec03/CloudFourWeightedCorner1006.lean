import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1006
def c18443 : Cut := ⟨18443,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-2994171014533179),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18443 : AnnotatedLeaf := [⟨⟨12297711291797892,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨857065704766599,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨7240580652410289,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨30713669244441940,[2, 1, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1053401247218188,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19895165897293025,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18443 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,3) .done (.branch (1,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done))) .done))
theorem check18443 : FifthStrict.CornerKernel.rawCheck f18443 t18443 c18443.box = true := by decide +kernel
theorem area18443 : StrictCut c18443 := physical c18443 f18443 t18443 check18443
def c18903 : Cut := ⟨18903,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,10611356628042660),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f18903 : AnnotatedLeaf := [⟨⟨1718615409490507,[0, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15312935514681097,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3644279308042698,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26342738893050869,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨5364536693926906,[0, 9, 2, 7, 10, 3, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19674488218735855,[0, 9, 6, 2, 7, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t18903 : CornerProof.Search := (.branch (0,0) (.branch (0,3) (.branch (2,3) .done .done) (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) (.branch (2,0) .done .done)) .done)) .done)
theorem check18903 : FifthStrict.CornerKernel.rawCheck f18903 t18903 c18903.box = true := by decide +kernel
theorem area18903 : StrictCut c18903 := physical c18903 f18903 t18903 check18903
def c19534 : Cut := ⟨19534,[(66026219018932111,70742377520284405),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,13598483966856391),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19534 : AnnotatedLeaf := [⟨⟨2287777017466880,[0, 2, 7, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3599508343244144,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19412802726980700,[0, 9, 6, 2, 7, 10, 3, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25735877068165583,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12594566325735309,[0, 6, 2, 7, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8427062556335317,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19534 : CornerProof.Search := (.branch (0,0) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done .done) (.branch (2,1) (.branch (2,0) .done .done) .done))) .done) .done)
theorem check19534 : FifthStrict.CornerKernel.rawCheck f19534 t19534 c19534.box = true := by decide +kernel
theorem area19534 : StrictCut c19534 := physical c19534 f19534 t19534 check19534
def c20343 : Cut := ⟨20343,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6119317785085377,-5439393586742557),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20343 : AnnotatedLeaf := [⟨⟨30089223743746890,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2777761598058336,[9, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8646628971544540,[2, 7, 1, 3, 4, 12, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨12430651236457957,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15886303874478028,[0, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2227024613642182,[9, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20343 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done (.branch (1,1) (.branch (0,1) (.branch (0,3) .done .done) .done) (.branch (0,3) .done .done)))) .done)
theorem check20343 : FifthStrict.CornerKernel.rawCheck f20343 t20343 c20343.box = true := by decide +kernel
theorem area20343 : StrictCut c20343 := physical c20343 f20343 t20343 check20343
def c20377 : Cut := ⟨20377,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-7479166181771017),(-3767261088295421,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f20377 : AnnotatedLeaf := [⟨⟨2136261516619591,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14476852217597530,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19011558176100182,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24415228351310978,[2, 7, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨737982461763439,[2, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11279711314536213,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t20377 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (0,1) (.branch (1,2) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done))) .done)
theorem check20377 : FifthStrict.CornerKernel.rawCheck f20377 t20377 c20377.box = true := by decide +kernel
theorem area20377 : StrictCut c20377 := physical c20377 f20377 t20377 check20377
def c20659 : Cut := ⟨20659,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f20659 : AnnotatedLeaf := [⟨⟨10895577673759861,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2085715634281514,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨779753239482927,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22845663472493328,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4232073786783844,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31218810231126459,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20659 : CornerProof.Search := (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) (.branch (1,0) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)) .done)
theorem check20659 : FifthStrict.CornerKernel.rawCheck f20659 t20659 c20659.box = true := by decide +kernel
theorem area20659 : StrictCut c20659 := physical c20659 f20659 t20659 check20659
def c21065 : Cut := ⟨21065,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f21065 : AnnotatedLeaf := [⟨⟨1276524344341777,[0, 9, 2, 10, 3, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨4985435423061787,[5, 10, 3, 1, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8886741214419392,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31852903984382800,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19665833237009427,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5390155834712750,[0, 9, 8, 5, 3, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21065 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (0,0) (.branch (1,3) .done (.branch (2,3) (.branch (1,1) .done .done) .done)) .done) .done)))
theorem check21065 : FifthStrict.CornerKernel.rawCheck f21065 t21065 c21065.box = true := by decide +kernel
theorem area21065 : StrictCut c21065 := physical c21065 f21065 t21065 check21065
def c21144 : Cut := ⟨21144,[(61310060517579817,66026219018932111),(88427971900355503,90196531338362613),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f21144 : AnnotatedLeaf := [⟨⟨907170232154828,[0, 9, 2, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19763923005889753,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13166695034376071,[2, 5, 1, 7, 12, 0]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16192737047668590,[2, 10, 1, 4, 7, 12, 0, 8]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4165256288876692,[2, 5, 10, 3, 7, 0, 9]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17861812428961999,[2, 5, 10, 11, 7, 0, 9, 8]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩]
def t21144 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done (.branch (0,3) (.branch (2,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)) .done))
theorem check21144 : FifthStrict.CornerKernel.rawCheck f21144 t21144 c21144.box = true := by decide +kernel
theorem area21144 : StrictCut c21144 := physical c21144 f21144 t21144 check21144
def cuts : List Cut := [c18443,c18903,c19534,c20343,c20377,c20659,c21065,c21144]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18443
  · exact area18903
  · exact area19534
  · exact area20343
  · exact area20377
  · exact area20659
  · exact area21065
  · exact area21144
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1006
