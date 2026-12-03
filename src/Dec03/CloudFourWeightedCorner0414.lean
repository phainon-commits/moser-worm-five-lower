import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0414
def c12486 : Cut := ⟨12486,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f12486 : AnnotatedLeaf := [⟨⟨2871559178740968,[0, 9, 2, 3, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10214643127661994,[0, 8, 5, 1, 12]⟩,.terminal⟩,⟨⟨13325756624620995,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9976874973083187,[0, 9, 5, 11, 12]⟩,.terminal⟩,⟨⟨15299240752775102,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20369519381045688,[0, 9, 5, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t12486 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
theorem check12486 : FifthStrict.CornerKernel.rawCheck f12486 t12486 c12486.box = true := by decide +kernel
theorem area12486 : StrictCut c12486 := physical c12486 f12486 t12486 check12486
def c12649 : Cut := ⟨12649,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12649 : AnnotatedLeaf := [⟨⟨5167525328469037,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4021701929220490,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8767184704430284,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35511865999456632,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8541946284352995,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10047369791998495,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12649 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
theorem check12649 : FifthStrict.CornerKernel.rawCheck f12649 t12649 c12649.box = true := by decide +kernel
theorem area12649 : StrictCut c12649 := physical c12649 f12649 t12649 check12649
def c12666 : Cut := ⟨12666,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-5439393586742557,-1359848396685640),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12666 : AnnotatedLeaf := [⟨⟨20580903740232389,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8095512091396726,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13180070450205681,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7640892732218500,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6673136906434976,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15887078117439662,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12666 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done .done) .done)
theorem check12666 : FifthStrict.CornerKernel.rawCheck f12666 t12666 c12666.box = true := by decide +kernel
theorem area12666 : StrictCut c12666 := physical c12666 f12666 t12666 check12666
def c12927 : Cut := ⟨12927,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f12927 : AnnotatedLeaf := [⟨⟨7087910001377296,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1156984904392239,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4046586803148706,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12138362275949001,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34846671652357459,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨12781078400703231,[6, 2, 7, 10, 1, 3, 4, 0]⟩,.terminal⟩]
def t12927 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
theorem check12927 : FifthStrict.CornerKernel.rawCheck f12927 t12927 c12927.box = true := by decide +kernel
theorem area12927 : StrictCut c12927 := physical c12927 f12927 t12927 check12927
def c12928 : Cut := ⟨12928,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12928 : AnnotatedLeaf := [⟨⟨7087910001377296,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1156984904392239,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4046586803148706,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12138362275949001,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨34846671652357459,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨12781078400703231,[6, 2, 7, 10, 1, 3, 4, 0]⟩,.terminal⟩]
def t12928 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
theorem check12928 : FifthStrict.CornerKernel.rawCheck f12928 t12928 c12928.box = true := by decide +kernel
theorem area12928 : StrictCut c12928 := physical c12928 f12928 t12928 check12928
def c13007 : Cut := ⟨13007,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f13007 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13007 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) .done)
theorem check13007 : FifthStrict.CornerKernel.rawCheck f13007 t13007 c13007.box = true := by decide +kernel
theorem area13007 : StrictCut c13007 := physical c13007 f13007 t13007 check13007
def c13013 : Cut := ⟨13013,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f13013 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13013 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
theorem check13013 : FifthStrict.CornerKernel.rawCheck f13013 t13013 c13013.box = true := by decide +kernel
theorem area13013 : StrictCut c13013 := physical c13013 f13013 t13013 check13013
def c13037 : Cut := ⟨13037,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f13037 : AnnotatedLeaf := [⟨⟨1135076945846512,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13561563961514366,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4754747940651191,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19193691075894079,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21449422784255601,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11963091329766185,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t13037 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
theorem check13037 : FifthStrict.CornerKernel.rawCheck f13037 t13037 c13037.box = true := by decide +kernel
theorem area13037 : StrictCut c13037 := physical c13037 f13037 t13037 check13037
def cuts : List Cut := [c12486,c12649,c12666,c12927,c12928,c13007,c13013,c13037]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12486
  · exact area12649
  · exact area12666
  · exact area12927
  · exact area12928
  · exact area13007
  · exact area13013
  · exact area13037
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0414
