import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0166
def c2168 : Cut := ⟨2168,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-1359848396685640,0),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]⟩
def f2168 : AnnotatedLeaf := [⟨⟨35949258622162944,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13526428215748352,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9850436127068672,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11629611616143360,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1101859456804608,[6, 2, 7, 1, 3, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t2168 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done))
def c2179 : Cut := ⟨2179,[(70742377520284405,71331897332953441),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-9956332876209325,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f2179 : AnnotatedLeaf := [⟨⟨12431040745774336,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13558026478482944,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15983039075146240,[7, 1, 11, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 3 8 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11707039408367360,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 4 8 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18378448330157056,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2179 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))))
def c2245 : Cut := ⟨2245,[(68973818082277294,69268577988611812),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-8879972565267777,-8610882487532389),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f2245 : AnnotatedLeaf := [⟨⟨9105658988409600,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨21624687688652800,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2859975055704320,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨24128489441811200,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨14338782863350016,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t2245 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))))
def c2296 : Cut := ⟨2296,[(66026219018932111,67205258644270184),(341331971535372243,343100530973379353),(7074237752028440,7958517471031995),(12918559768513571,13598483966856391),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f2296 : AnnotatedLeaf := [⟨⟨11298239911198720,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,.terminal⟩,⟨⟨16621962061095424,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩,⟨⟨28495808945378048,[5, 0, 6, 2, 7, 1, 8]⟩,.terminal⟩,⟨⟨13908186355094528,[4, 0, 6, 2, 7, 1, 11]⟩,.terminal⟩,⟨⟨1733396765161216,[1, 8, 5, 0, 6, 2]⟩,.terminal⟩]
def t2296 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done) .done)
def c2297 : Cut := ⟨2297,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(4863538454519552,5305678314021330),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1614540466412324)]⟩
def f2297 : AnnotatedLeaf := [⟨⟨33905196455519488,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12181352083127040,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9645540498299648,[7, 1, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9396153109374464,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6929351891607296,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩]
def t2297 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)
def c2299 : Cut := ⟨2299,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(10878787173485113,11558711371827932),(-7534522176590841,-7265432098855454),(6119317785085375,6799241983428195),(-8879972565267777,-8610882487532389),(2719696793371278,4079545190056917),(-2421810699618486,-2152720621883098)]⟩
def f2299 : AnnotatedLeaf := [⟨⟨33494835971111168,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨15373755029942528,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10870083606831616,[7, 10, 1, 3, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9376011847432960,[7, 10, 11, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2942907582609664,[0, 2, 7, 1, 5]⟩,.terminal⟩]
def t2299 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done)
def c4543 : Cut := ⟨4543,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4543 : AnnotatedLeaf := [⟨⟨6844132535834624,[1, 11, 5, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨21000864335845376,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨16108254481818112,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨16010160471007488,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨12094182213422336,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩]
def t4543 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done)
def c5398 : Cut := ⟨5398,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5398 : AnnotatedLeaf := [⟨⟨7679440255402752,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨15593970125341440,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨16281967045725184,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨28397414967884800,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨4104801643573760,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩]
def t5398 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done)))
def cuts : List Cut := [c2168,c2179,c2245,c2296,c2297,c2299,c4543,c5398]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2168,t2168,c2168.box),(f2179,t2179,c2179.box),(f2245,t2245,c2245.box),(f2296,t2296,c2296.box),(f2297,t2297,c2297.box),(f2299,t2299,c2299.box),(f4543,t4543,c4543.box),(f5398,t5398,c5398.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2168 : FifthStrict.CornerKernel.rawCheck f2168 t2168 c2168.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2168 : StrictCut c2168 := physical c2168 f2168 t2168 check2168
theorem check2179 : FifthStrict.CornerKernel.rawCheck f2179 t2179 c2179.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2179 : StrictCut c2179 := physical c2179 f2179 t2179 check2179
theorem check2245 : FifthStrict.CornerKernel.rawCheck f2245 t2245 c2245.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2245 : StrictCut c2245 := physical c2245 f2245 t2245 check2245
theorem check2296 : FifthStrict.CornerKernel.rawCheck f2296 t2296 c2296.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2296 : StrictCut c2296 := physical c2296 f2296 t2296 check2296
theorem check2297 : FifthStrict.CornerKernel.rawCheck f2297 t2297 c2297.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2297 : StrictCut c2297 := physical c2297 f2297 t2297 check2297
theorem check2299 : FifthStrict.CornerKernel.rawCheck f2299 t2299 c2299.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2299 : StrictCut c2299 := physical c2299 f2299 t2299 check2299
theorem check4543 : FifthStrict.CornerKernel.rawCheck f4543 t4543 c4543.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4543 : StrictCut c4543 := physical c4543 f4543 t4543 check4543
theorem check5398 : FifthStrict.CornerKernel.rawCheck f5398 t5398 c5398.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5398 : StrictCut c5398 := physical c5398 f5398 t5398 check5398
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2168
  · exact area2179
  · exact area2245
  · exact area2296
  · exact area2297
  · exact area2299
  · exact area4543
  · exact area5398
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0166
